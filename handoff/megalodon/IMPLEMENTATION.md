# Implementation notes for the sketch exporter

## Where the earlier work stopped

The native HOL Light → Miz3 exporter already recovers the author's intermediate assertions. The older HOL Light → Megalodon project has a typed statement compiler, reviewed mappings, generated native definitions, God1 infrastructure, literal semantics, some checked transports and several proof pilots. Use those assets selectively. Kernel replay, searching for rewrite chains, solving MESON goals and proving individual bridges consumed substantial effort without providing a scalable account of the source proof structure. The first output here is an **admitted argument in native mathematical language**. A claim can faithfully describe a step whose justification is still open.

Use the published `dev/proofs-v1` code as the reproducible baseline. The new machine needs the two repositories and the pinned checker. Earlier private experiment directories and recording-kernel images are unnecessary for this phase.

## 1. Read the actual edition

Use the working Miz3 branch for new results. Snapshot the following files from the same commit, then check the corresponding corpus archive.

| Input | Meaning |
| --- | --- |
| `miz3-reference/revision.txt` | Original HOL Light pin `433477862bb90b328a593e012e09390e99b2439b`. This differs from a commit of the generated tree. |
| `correspondence.jsonl` in that directory | One record per placement. Preserve `selector`, original path, both half-open byte ranges, `kind`, `kernel_rule`, proof hash and any `standalone_prefix`. |
| `source-proofs.tsv` | Join by the entire selector. Read the ZIP member named in `proof` and check its `proof_sha256`. This resolves competing renderings from multiple runs. |
| `original-sequents.zip` | Member `md5(selector.encode()).hexdigest() + ".sequent"`. Check its bytes against `sequent_sha256` from the row. The first term is the conclusion. Later terms are sorted hypotheses. |
| `profiles.tsv`, `sources.tsv`, `proof-provenance-by-proof.tsv`, `prerequisites/by-binding.tsv` | Original drivers, checked source editions, proof origin and shadowed prerequisites. Retain the source context for every row. |
| `proof-typing-*.tsv` | These are measurements of printed type annotations. Typed terms for local claims come from the reader. |

For the pinned edition the 47,317 placements comprise 45,496 bindings, 1,412 local proofs and 409 expressions. Of the 47,317, 373 carry an open-sequent replay rule. A single theorem name can be shadowed or reused in another theory. Preserve repeated visits separately from placements. The original source includes declarations, tactics and runtime proof generators as well as theorems.

Use the standalone `.miz` member when starting from disk. Some inline replacements contain only a block or `by` clause because the surrounding OCaml call supplies the goal. The stored standalone proof includes the header. The [archive reader](https://github.com/JUrban/hol-light-miz3/blob/de7e8ec3b76ba6fa61105f5f3e12d6f2ce02ee9d/miz3/miz3_hol_recheck.ml) and [inline reader](https://github.com/JUrban/hol-light-miz3/blob/de7e8ec3b76ba6fa61105f5f3e12d6f2ce02ee9d/miz3/miz3_inline.ml) show both paths.

## 2. Capture typed statements in Miz3 once

Add an opt-in observer in a separate worker checkout. Test that enabling it leaves ordinary proof results byte-identical. Use the existing successful reader context or its saved checkpoint. HOL notation, overload priorities, definitions, lexical module facts and previous declarations all affect parsing.

- The algebraic types `step`, `substep`, `just` and `by_item` live in [miz3.ml](https://github.com/JUrban/hol-light-miz3/blob/de7e8ec3b76ba6fa61105f5f3e12d6f2ce02ee9d/miz3/miz3.ml#L57). The regular path calls `parse_proof` and `miz3_checked_theorem`. The latter discards `steps'` after receiving `steps', errors, th`. Save these steps provisionally on success. Use the native quotation mode for upstream Miz3 bodies. The abbreviated inline path also calls `miz3_check_proof false` directly.
- Capture the actual local goal and assumptions where the checker interprets each step. Look at `tactic_of_step`, `tactic_of_just`, `fix_thesis`, `fix_dots'`, `term_of_now` and `terms_of_cases`. Parsed terms alone can contain `thesis`, ellipses or implicit block conclusions. In particular `Now` gets its conclusion from its body. A tactic closure is executable OCaml. Persist references, input goals and textual hints only.
- `Miz3_inline.on_checked` receives the final selector and theorem. It is too late there to recover intermediate assertions. Associate the pending tree with the current selector before the read, handle nested prerequisite reads separately, and commit only after the external comparison with the original full sequent. Discard failed and speculative branches. For `UNDISCH n`, preserve both the closed proof formula and the recovered open sequent under the reader's rule. Keep hypotheses as hypotheses inside the proof.
- Start by instrumenting the worker's next ordinary checks. For historical batches, parse the saved bodies in their matching original contexts. Reuse earlier checked evidence for unchanged proof bytes and unchanged context. Replay a proof when resolution of a local goal demands it. Avoid a new full HOL bootstrap for each theorem.

Write one record per source position. Keep a tree of ordered steps with stable paths, enclosing scopes, introduced variables, assumptions, claims, witnesses, cases, labels, resolved dependencies, source hints and source ranges. Keep final and local terms typed. Preserve the difference between a reference to an earlier step, a HOL theorem, a tactic and a hole. Record unresolved tactics as hints on the relevant admission. A string search for capitalized names loses local scoping and gives false citations.

## 3. Use the existing statement compiler

Start in [hol2mg](https://github.com/JUrban/hol2mg/tree/4866a2b15988c1b278cb56b396b83997fe839b7b). Read the build and mapping setup in `bin/main.ml`, then these functions.

| Existing implementation | How to use it |
| --- | --- |
| `hol_export/export.ml` | Reuse the kernel destructors `Hol2mg.json_of_type` and `Hol2mg.json_of_term []` for local HOL terms. Extract the pure serializers if loading the whole file would run `update_database.ml` inside a sensitive context. Keep lexical variables along with the terms. |
| `lib/hol.ml` | `Hol.tm_of_json`, `Hol.type_of`, `Hol.check_sequent`, `open_with` and `abstract_free` provide typed terms and capture-safe binder operations. Reject a type error at the affected position. |
| `lib/registry.ml`, `mappings/*.json` | Reuse `Registry.load`, `find_const`, type schemes, argument roles and reviewed templates. Follow the profile's ordered mappings. Include constants that occur only inside the proof. |
| `lib/elab.ml` | Reuse `elab_sequent` for the outer statement. Factor out its context construction and binder handling so that local claims can call `elab ctx tm VProp` with enclosing variables already registered. Use the definition and type-definition passes in `bin/main.ml` before translating the corresponding references. |
| `lib/rewrite.ml`, `lib/emptycase.ml`, `lib/mg.ml` | Share approved rewrites, the top-level empty-carrier decision, target syntax tree, fresh names and `Mg.to_string`. Use the printer's precedence and notation rules. |
| `mglib/native/` and `mglib/God1.{mgs,index}` | The portable checker context is in `check-examples.sh`. Profile-specific generated definitions must precede users of those definitions. |

**The most likely translation bug is closing a local claim as a theorem.** `Elab.elab_sequent` universally closes free variables, inserts type parameters and nonemptiness premises, and can generalize away some premises. Repeating this inside a proof can turn `P t` under an induction hypothesis into a fresh universal assertion. Choose the outer signature once. Maintain a lexical environment keyed by binder identity, spelling and type, with fresh target names for shadowed variables. Keep the public theorem's chosen views fixed and coerce local occurrences when necessary. Use `Fun.protect` or immutable scope snapshots when leaving a block, including failure paths.

HOL predicates can be native propositions, meta-level predicates or subsets. Functions used as values can require a graph representation. HOL Boolean data and propositions have distinct native views. HOL `num`, `int` and `real` use `omega`, `int` and `R`. Lists use `finseq A`. Preserve the exact printed statement and any side conditions required by the existing mapping. For example `REVERSE_REVERSE` retains `A <> Empty`, while `LIST_OF_SET_SING` quantifies over `a :e A` and has already passed the empty-case generalization. A missing carrier or unknown constant goes into the mapping queue with its fully instantiated HOL type.

**Sequent format detail.** Miz3 stores a bound variable's level from the outside. The `hol2mg` IR stores its index from the inside. At binder depth `d` use `d - 1 - level`. A variable introduced by a Miz3 `let` may appear free in the HOL term of a later claim. Resolve it through the proof scope. The audit reproduces `Hol2mg.hash_of_sequent` for candidate lookup, including numbered invented type variables. Its Core check independently reserializes the committed typed JSON. A hash alone cannot verify the theory, the target proposition or a proof.

## 4. Lower the argument into native Megalodon

| Miz3 construct | Suggested first output |
| --- | --- |
| `Parameter`, `Let` | Align with the outer binders and introduce the native variables. A bounded quantifier usually requires `let x. assume Hx: x :e A.` |
| `Assume`, `Suppose` | Introduce the translated assumption in its proper scope. Match the current goal. An assumption introduced by a case split belongs inside that branch. |
| `Set` | Preserve a readable local definition with `set P := ... .` for a predicate or value. Translate the right side before extending the environment. |
| `Have`, nested `Proof`, `Now` | Emit a named `claim H: ... .` with a brace-delimited subproof. Recursively preserve the body. For an opaque leaf use `{ admit. }`. |
| `Thus`, `Qed` | Use `prove ... .` when the claim is exactly the current target. If a conjunct or rewrite advances the thesis, retain it as a claim and track the remaining obligation. End an incomplete outer theorem with `Admitted.` |
| `Consider`, `Take` | Retain the existential claim and scoped eliminator, or the actual `witness`. Bounded witnesses create membership obligations. See `examples/arith.mg`. |
| `Cases` | Keep each branch with its hypothesis and common conclusion. When a direct eliminator is unavailable, emit separate conditional claims and admit the final combination. Prevent label leakage across cases. |
| `By`, `Exec`, helper tactics | Preserve available theorem references and tactic text in the sidecar. Retain the nearest resolved mathematical obligation. Keep genuinely one-step proofs short. Flag unresolved control-flow effects as partial. |

The pinned checker distinguishes lower-case `admit.` for one current goal from `Admitted.` for ending the entire theorem. Reserve `Qed.` for fully discharged proofs. Preserve existing native proofs in their own modules. Keep each claim's unresolved prerequisites in the sidecar even where the target proof is admitted. Checking a sketch tests the language and proof-state transitions. Review mathematical correspondence separately. Never fill a gap with an axiom, arbitrary `True`, invented notation or an assumed theorem identical to the target.

## 5. Scale and check

1. Produce the three example structures automatically, then cover the 2,462 Core candidates. Add a direct proof, a case split such as `DIV_MONO` in `arith.ml`, a shadowed name, a polymorphic predicate used as data, and an open sequent. Test that a deliberately unbound variable, wrong current goal and changed outer statement fail the appropriate checks.
2. Run the exporter in parallel across independent original contexts, keeping private OCaml states isolated. Use the worker's existing ordered dependency checkpoints and warm forks. Keep pure term translation and Megalodon checks in a separate queue. Amortize God1 startup over batches of small sketches and bisect a failing batch. Share the total 20-CPU and 60-GB allocation with ongoing Miz3 work and adapt concurrency to measured peak memory.
3. Prioritize substantial matched developments such as `Multivariate/metric.ml`, `Multivariate/topology.ml` and `Multivariate/vectors.ml`. In parallel, extend the original statement export to profiles with large gaps such as ring theory and real analysis. The old profile named `multivariate` has 17,526 items in its committed manifest. Use actual coverage to plan additional profiles.
4. Save immutable results by source pin, original profile and ordered loads, selector, proof and sequent hashes, mapping and definition hashes, exporter version and checker revision. Publish successful shards and individual failures atomically. Retain provenance for edited or upstream proofs. Make the next run consume changed selectors and affected dependencies.
5. For each translated statement compare the target syntax tree or regenerated header with the matching native statement. Have the Megalodon checker process the actual printed shard. Track local admission counts, the final theorem admission, missing claims and resolved dependencies. The legacy `exact_native`, `transport_required`, `generalization_required`, `native_reuse` and `pending_mapping` statuses describe the translation. Preserve the existing certification metadata independently.

## Later integration with ProofAssembly

The pinned signature, index and native files let this phase run offline. The project owner also identified existing Megalodon real analysis, Godement and the basic library. When extending mappings, check the exact definitions and proposition identifiers in the target signature before selecting a library fact. Record any transport or different normalization separately. The sketch run can proceed while these alignments are investigated.

- [Real analysis reference 1](https://proofassembly.org/explorer/?view=megalodon&id=a7b6a3505dc151ef82ec0641a0c959e0da8638b599736bc5d431469d55dceefd) · [Real analysis reference 2](https://proofassembly.org/explorer/?view=megalodon&id=dc283dfb7f6e8de5796beb05c113ac72712f0c2a534a21dc72039fc762ff4592)
- [Godement reference](https://proofassembly.org/explorer/?view=megalodon&id=a75a08b12135cc62198acd5c82592db700648199155ad431ba0895a5127853e7) · [Basic library reference](https://proofassembly.org/explorer/?view=megalodon&id=52863c0d75274ccdca60f208edf63eca655c5b69bb447ead26a4fceb51f26d65)

The detailed semantic and proof history is in [DESIGN sections 20–24](https://github.com/JUrban/hol2mg/blob/4866a2b15988c1b278cb56b396b83997fe839b7b/docs/DESIGN.md). The [audit response](https://github.com/JUrban/hol2mg/blob/4866a2b15988c1b278cb56b396b83997fe839b7b/docs/audits/2026-09-04-audit-3-response.md) discusses the cost of native proof search. Keep kernel recording, proof import and bridge synthesis off the critical path of this first pass.
