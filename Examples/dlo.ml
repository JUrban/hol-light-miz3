(* ========================================================================= *)
(* Dense linear order decision procedure for reals, by Sean McLaughlin.      *)
(* ========================================================================= *)

prioritize_real();;

(* ---------------------------------------------------------------------- *)
(*  Util                                                                  *)
(* ---------------------------------------------------------------------- *)

let list_conj =
  let t_tm = `T` in
  fun l -> if l = [] then t_tm else end_itlist (curry mk_conj) l;;

let mk_lt = mk_binop `(<)`;;

(* ---------------------------------------------------------------------- *)
(*  cnnf                                                                  *)
(* ---------------------------------------------------------------------- *)

let DOUBLE_NEG_CONV =
  let dn_thm = TAUT `!x. ~(~ x) <=> x` in
  let dn_conv =
    fun tm ->
      let tm' = dest_neg (dest_neg tm) in
        ISPEC tm' dn_thm in
    dn_conv;;

let IMP_CONV =
  let i_thm = TAUT `!a b. (a ==> b) <=> (~a \/ b)` in
  let i_conv =
    fun tm ->
      let (a,b) = dest_imp tm in
        ISPECL [a;b] i_thm in
    i_conv;;

let BEQ_CONV =
  let beq_thm = TAUT `!a b. (a = b) <=> (a /\ b \/ ~a /\ ~b)` in
  let beq_conv =
    fun tm ->
      let (a,b) = dest_eq tm in
        ISPECL [a;b] beq_thm in
    beq_conv;;

let NEG_AND_CONV =
  let na_thm = TAUT `!a b. ~(a /\ b) <=> (~a \/ ~b)` in
  let na_conv =
    fun tm ->
      let (a,b) = dest_conj (dest_neg tm) in
        ISPECL [a;b] na_thm in
    na_conv;;

let NEG_OR_CONV =
  let no_thm = TAUT `!a b. ~(a \/ b) <=> (~a /\ ~b)` in
  let no_conv =
    fun tm ->
      let (a,b) = dest_disj (dest_neg tm) in
        ISPECL [a;b] no_thm in
    no_conv;;

let NEG_IMP_CONV =
  let ni_thm = TAUT `!a b. ~(a ==> b) <=> (a /\ ~b)` in
  let ni_conv =
    fun tm ->
      let (a,b) = dest_imp (dest_neg tm) in
        ISPECL [a;b] ni_thm in
    ni_conv;;

let NEG_BEQ_CONV =
  let nbeq_thm = TAUT `!a b. ~(a = b) <=> (a /\ ~b \/ ~a /\ b)` in
  let nbeq_conv =
    fun tm ->
      let (a,b) = dest_eq (dest_neg tm) in
        ISPECL [a;b] nbeq_thm in
    nbeq_conv;;


(* tm = (p /\ q0) \/ (~p /\ q1) *)
let dest_cases tm =
  try
    let (l,r) = dest_disj tm in
    let (p,q0) = dest_conj l in
    let (np,q1) = dest_conj r in
      if mk_neg p = np then (p,q0,q1) else failwith "not a cases term"
  with Failure _ -> failwith "not a cases term";;

let is_cases = can dest_cases;;

let CASES_CONV =
  let c_thm =
    TAUT `!p q0 q1. ~(p /\ q0 \/ ~p /\ q1) <=> (p /\ ~q0 \/ ~p /\ ~q1)` in
  let cc =
    fun tm ->
      let (p,q0,q1) = dest_cases tm in
        ISPECL [p;q0;q1] c_thm in
    cc;;

let QE_SIMPLIFY_CONV =
  let NOT_EXISTS_UNIQUE_THM = Miz3_inline.prove
   (`~(?!x. P x) <=> (!x. ~P x) \/ ?x x'. P x /\ P x' /\ ~(x = x')`,
    ("@binding:Examples/dlo.ml:99:30:__miz3_local_2783:0", {miz|parameter P be ?143122->bool;
~(?!(x:?143122). (P:?143122->bool) (x:?143122)) =
((!(x:?143122). ~(P:?143122->bool) (x:?143122)) \/
 (?(x:?143122) (x':?143122).
      (P:?143122->bool) (x:?143122) /\
      (P:?143122->bool) (x':?143122) /\
      ~((x:?143122) = (x':?143122)))) [1]
proof
  ((!(x:?143122). ~(P:?143122->bool) (x:?143122)) \/
   ~(!(x:?143122) (x':?143122).
         (P:?143122->bool) (x:?143122) /\
         (P:?143122->bool) (x':?143122)
         ==> (x:?143122) = (x':?143122))) =
  ((!(x:?143122). ~(P:?143122->bool) (x:?143122)) \/
   (?(x:?143122) (x':?143122).
        (P:?143122->bool) (x:?143122) /\
        (P:?143122->bool) (x':?143122) /\
        ~((x:?143122) = (x':?143122)))) [2]
    by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; CONJ_ASSOC];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; DE_MORGAN_THM; NOT_EXISTS_THM]),2;
|miz})) in
  let tauts =
    [TAUT `~(~p) <=> p`;
     TAUT `~(p /\ q) <=> ~p \/ ~q`;
     TAUT `~(p \/ q) <=> ~p /\ ~q`;
     TAUT `~(p ==> q) <=> p /\ ~q`;
     TAUT `p ==> q <=> ~p \/ q`;
     NOT_FORALL_THM;
     NOT_EXISTS_THM;
     EXISTS_UNIQUE_THM;
     NOT_EXISTS_UNIQUE_THM;
     TAUT `~(p = q) <=> (p /\ ~q) \/ (~p /\ q)`;
     TAUT `(p = q) <=> (p /\ q) \/ (~p /\ ~q)`;
     TAUT `~(p /\ q \/ ~p /\ r) <=> p /\ ~q \/ ~p /\ ~r`] in
  GEN_REWRITE_CONV TOP_SWEEP_CONV tauts;;

let CNNF_CONV =
  let refl_conj = REFL `(/\)`
  and refl_disj = REFL `(\/)` in
  fun lfn_conv ->
    let rec cnnf_conv tm =
      if is_conj tm  then
        let (p,q) = dest_conj tm in
        let thm1 = cnnf_conv p in
        let thm2 = cnnf_conv q in
          MK_COMB (MK_COMB (refl_conj,thm1),thm2)
      else if is_disj tm  then
        let (p,q) = dest_disj tm in
        let thm1 = cnnf_conv p in
        let thm2 = cnnf_conv q in
          MK_COMB (MK_COMB (refl_disj,thm1),thm2)
      else if is_imp tm then
        let (p,q) = dest_imp tm in
        let thm1 = cnnf_conv (mk_neg p) in
        let thm2 = cnnf_conv q in
          TRANS (IMP_CONV tm) (MK_COMB(MK_COMB(refl_disj,thm1),thm2))
      else if is_iff tm then
        let (p,q) = dest_eq tm in
        let pthm = cnnf_conv p in
        let qthm = cnnf_conv q in
        let npthm = cnnf_conv (mk_neg p) in
        let nqthm = cnnf_conv (mk_neg q) in
        let thm1 = MK_COMB(MK_COMB(refl_conj,pthm),qthm) in
        let thm2 = MK_COMB(MK_COMB(refl_conj,npthm),nqthm) in
          TRANS (BEQ_CONV tm) (MK_COMB(MK_COMB(refl_disj,thm1),thm2))
      else if is_neg tm then
        let tm' = dest_neg tm in
          if is_neg tm' then
            let tm'' = dest_neg tm' in
            let thm = cnnf_conv tm in
              TRANS (DOUBLE_NEG_CONV tm'') thm
          else if is_conj tm' then
            let (p,q) = dest_conj tm' in
            let thm1 = cnnf_conv (mk_neg p) in
            let thm2 = cnnf_conv (mk_neg q) in
              TRANS (NEG_AND_CONV tm) (MK_COMB(MK_COMB(refl_disj,thm1),thm2))
          else if is_cases tm' then
            let (p,q0,q1) = dest_cases tm in
            let thm1 = cnnf_conv (mk_conj(p,mk_neg q0)) in
            let thm2 = cnnf_conv (mk_conj(mk_neg p,mk_neg q1)) in
              TRANS (CASES_CONV tm) (MK_COMB(MK_COMB(refl_disj,thm1),thm2))
          else if is_disj tm' then
            let (p,q) = dest_disj tm' in
            let thm1 = cnnf_conv (mk_neg p) in
            let thm2 = cnnf_conv (mk_neg q) in
              TRANS (NEG_OR_CONV tm) (MK_COMB(MK_COMB(refl_conj,thm1),thm2))
          else if is_imp tm' then
            let (p,q) = dest_imp tm' in
            let thm1 = cnnf_conv p in
            let thm2 = cnnf_conv (mk_neg q) in
              TRANS (NEG_IMP_CONV tm) (MK_COMB(MK_COMB(refl_conj,thm1),thm2))
          else if is_iff tm' then
            let (p,q) = dest_eq tm' in
            let pthm = cnnf_conv p in
            let qthm = cnnf_conv q in
            let npthm = cnnf_conv (mk_neg p) in
            let nqthm = cnnf_conv (mk_neg q) in
            let thm1 = MK_COMB (MK_COMB(refl_conj,pthm),nqthm) in
            let thm2 = MK_COMB(MK_COMB(refl_conj,npthm),qthm) in
              TRANS (NEG_BEQ_CONV tm) (MK_COMB(MK_COMB(refl_disj,thm1),thm2))
          else lfn_conv tm
      else lfn_conv tm in
      QE_SIMPLIFY_CONV THENC cnnf_conv THENC QE_SIMPLIFY_CONV;;


(*

let tests = [
`~(a /\ b)`;
`~(a \/ b)`;
`~(a ==> b)`;
`~(a:bool <=> b)`;
`~ ~ a`;
];;

map (CNNF_CONV (fun x -> REFL x)) tests;;
*)


(* ---------------------------------------------------------------------- *)
(*  Real Lists                                                            *)
(* ---------------------------------------------------------------------- *)

let MINL = new_recursive_definition list_RECURSION
  `(MINL [] default = default) /\
   (MINL (CONS h t) default = min h (MINL t default))`;;

let MAXL = new_recursive_definition list_RECURSION
  `(MAXL [] default = default) /\
   (MAXL (CONS h t) default = max h (MAXL t default))`;;

let MAX_LT = Miz3_inline.prove
 (`!x y z. max x y < z <=> x < z /\ y < z`,
  ("@binding:Examples/dlo.ml:213:4:MAX_LT:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_max:real->real->real) (x:real) (y:real))
    (z:real) =
    ((real_lt:real->real->bool) (x:real) (z:real) /\
     (real_lt:real->real->bool) (y:real) (z:real)) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool)
      (if (real_le:real->real->bool) (x:real) (y:real)
       then (y:real)
       else (x:real))
      (z:real) =
      ((real_lt:real->real->bool) (x:real) (z:real) /\
       (real_lt:real->real->bool) (y:real) (z:real)) [2]
    by MESON_TAC [REAL_LET_TRANS; REAL_LE_TOTAL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_max]),2;
|miz}));;

let MIN_GT = Miz3_inline.prove
 (`!x y z. x < real_min y z <=> x < y /\ x < z`,
  ("@binding:Examples/dlo.ml:217:4:MIN_GT:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (x:real)
    ((real_min:real->real->real) (y:real) (z:real)) =
    ((real_lt:real->real->bool) (x:real) (y:real) /\
     (real_lt:real->real->bool) (x:real) (z:real)) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) (x:real)
      (if (real_le:real->real->bool) (y:real) (z:real)
       then (y:real)
       else (z:real)) =
      ((real_lt:real->real->bool) (x:real) (y:real) /\
       (real_lt:real->real->bool) (x:real) (z:real)) [2]
    by MESON_TAC [REAL_LTE_TRANS; REAL_LE_TOTAL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_min]),2;
|miz}));;

let ALL_LT_LEMMA = Miz3_inline.prove
 (`!left x lefts. ALL (\l. l < x) (CONS left lefts) <=> MAXL lefts left < x`,
  ("@binding:Examples/dlo.ml:221:4:ALL_LT_LEMMA:0", {miz|!(left:real) (x:real) (lefts:(real)list).
    (ALL:(real->bool)->(real)list->bool)
    (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
    ((CONS:real->(real)list->(real)list) (left:real)
    (lefts:(real)list)) =
    (real_lt:real->real->bool)
    ((MAXL:(real)list->real->real) (lefts:(real)list) (left:real))
    (x:real) [1]
proof
  let left be real;
  !(x:real) (lefts:(real)list).
      (ALL:(real->bool)->(real)list->bool)
      (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
      ((CONS:real->(real)list->(real)list) (left:real)
      (lefts:(real)list)) =
      (real_lt:real->real->bool)
      ((MAXL:(real)list->real->real) (lefts:(real)list) (left:real))
      (x:real) [2]
  proof
    let x be real;
    (ALL:(real->bool)->(real)list->bool)
    (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
    [(left:real)] =
    (real_lt:real->real->bool)
    ((MAXL:(real)list->real->real) [] (left:real))
    (x:real) [3] by REWRITE_TAC [MAXL; ALL];
    !(h:real) (t:(real)list).
        (ALL:(real->bool)->(real)list->bool)
        (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
        ((CONS:real->(real)list->(real)list) (left:real)
        (t:(real)list)) =
        (real_lt:real->real->bool)
        ((MAXL:(real)list->real->real) (t:(real)list) (left:real))
        (x:real)
        ==> (ALL:(real->bool)->(real)list->bool)
            (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
            ((CONS:real->(real)list->(real)list) (left:real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) =
            (real_lt:real->real->bool)
            ((MAXL:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            (left:real))
            (x:real) [4]
    proof
      let h be real;
      let t be (real)list;
      assume (ALL:(real->bool)->(real)list->bool)
             (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
             ((CONS:real->(real)list->(real)list) (left:real)
             (t:(real)list)) =
             (real_lt:real->real->bool)
             ((MAXL:(real)list->real->real) (t:(real)list) (left:real))
             (x:real) [5];
      ((real_lt:real->real->bool) (left:real) (x:real) /\
       (real_lt:real->real->bool) (h:real) (x:real)) =
      ((real_lt:real->real->bool) (h:real) (x:real) /\
       (real_lt:real->real->bool) (left:real) (x:real)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MAX_LT]),5;
      ((real_lt:real->real->bool) (left:real) (x:real) /\
       (real_lt:real->real->bool) (h:real) (x:real) /\
       (ALL:(real->bool)->(real)list->bool)
       (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
       []) =
      (real_lt:real->real->bool)
      ((real_max:real->real->real) (h:real)
      ((MAXL:(real)list->real->real) [] (left:real)))
      (x:real) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAXL; MAX_LT]),5,6;
      !(h':real) (t':(real)list).
          ((real_lt:real->real->bool) (left:real) (x:real) /\
           (real_lt:real->real->bool) (h:real) (x:real) /\
           (ALL:(real->bool)->(real)list->bool)
           (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
           (t':(real)list)) =
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (h:real)
          ((MAXL:(real)list->real->real) (t':(real)list) (left:real)))
          (x:real)
          ==> ((real_lt:real->real->bool) (left:real) (x:real) /\
               (real_lt:real->real->bool) (h:real) (x:real) /\
               (ALL:(real->bool)->(real)list->bool)
               (\(l:real).
                    (real_lt:real->real->bool) (l:real) (x:real))
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))) =
              (real_lt:real->real->bool)
              ((real_max:real->real->real) (h:real)
              ((MAXL:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))
              (left:real)))
              (x:real) [8]
      proof
        let h' be real;
        let t' be (real)list;
        assume ((real_lt:real->real->bool) (left:real) (x:real) /\
                (real_lt:real->real->bool) (h:real) (x:real) /\
                (ALL:(real->bool)->(real)list->bool)
                (\(l:real).
                     (real_lt:real->real->bool) (l:real) (x:real))
                (t':(real)list)) =
               (real_lt:real->real->bool)
               ((real_max:real->real->real) (h:real)
               ((MAXL:(real)list->real->real) (t':(real)list)
               (left:real)))
               (x:real) [9];
        ((real_lt:real->real->bool) (left:real) (x:real) /\
         (real_lt:real->real->bool) (h:real) (x:real) /\
         (real_lt:real->real->bool) (h':real) (x:real) /\
         (ALL:(real->bool)->(real)list->bool)
         (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
         (t':(real)list)) =
        ((real_lt:real->real->bool) (h:real) (x:real) /\
         (real_lt:real->real->bool) (h':real) (x:real) /\
         (real_lt:real->real->bool)
         ((MAXL:(real)list->real->real) (t':(real)list) (left:real))
         (x:real)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MAX_LT]),5,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MAXL; MAX_LT]),5,9,10;
      !(t:(real)list).
          ((real_lt:real->real->bool) (left:real) (x:real) /\
           (real_lt:real->real->bool) (h:real) (x:real) /\
           (ALL:(real->bool)->(real)list->bool)
           (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
           (t:(real)list)) =
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (h:real)
          ((MAXL:(real)list->real->real) (t:(real)list) (left:real)))
          (x:real) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,7,8;
      ((real_lt:real->real->bool) (left:real) (x:real) /\
       (real_lt:real->real->bool) (h:real) (x:real) /\
       (ALL:(real->bool)->(real)list->bool)
       (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
       (t:(real)list)) =
      (real_lt:real->real->bool)
      ((real_max:real->real->real) (h:real)
      ((MAXL:(real)list->real->real) (t:(real)list) (left:real)))
      (x:real) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:real list"), (parse_term "t:real list"))),5,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAXL; ALL]),5,12;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let ALL_GT_LEMMA = Miz3_inline.prove
 (`!right x rights.
        ALL (\r. x < r) (CONS right rights) <=> x < MINL rights right`,
  ("@binding:Examples/dlo.ml:227:4:ALL_GT_LEMMA:0", {miz|!(right:real) (x:real) (rights:(real)list).
    (ALL:(real->bool)->(real)list->bool)
    (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
    ((CONS:real->(real)list->(real)list) (right:real)
    (rights:(real)list)) =
    (real_lt:real->real->bool) (x:real)
    ((MINL:(real)list->real->real) (rights:(real)list) (right:real)) [1]
proof
  let right be real;
  !(x:real) (rights:(real)list).
      (ALL:(real->bool)->(real)list->bool)
      (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
      ((CONS:real->(real)list->(real)list) (right:real)
      (rights:(real)list)) =
      (real_lt:real->real->bool) (x:real)
      ((MINL:(real)list->real->real) (rights:(real)list) (right:real)) [2]
  proof
    let x be real;
    (ALL:(real->bool)->(real)list->bool)
    (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
    [(right:real)] =
    (real_lt:real->real->bool) (x:real)
    ((MINL:(real)list->real->real) [] (right:real)) [3]
      by REWRITE_TAC [MINL; ALL];
    !(h:real) (t:(real)list).
        (ALL:(real->bool)->(real)list->bool)
        (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
        ((CONS:real->(real)list->(real)list) (right:real)
        (t:(real)list)) =
        (real_lt:real->real->bool) (x:real)
        ((MINL:(real)list->real->real) (t:(real)list) (right:real))
        ==> (ALL:(real->bool)->(real)list->bool)
            (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
            ((CONS:real->(real)list->(real)list) (right:real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) =
            (real_lt:real->real->bool) (x:real)
            ((MINL:(real)list->real->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            (right:real)) [4]
    proof
      let h be real;
      let t be (real)list;
      assume (ALL:(real->bool)->(real)list->bool)
             (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
             ((CONS:real->(real)list->(real)list) (right:real)
             (t:(real)list)) =
             (real_lt:real->real->bool) (x:real)
             ((MINL:(real)list->real->real) (t:(real)list)
             (right:real)) [5];
      ((real_lt:real->real->bool) (x:real) (right:real) /\
       (real_lt:real->real->bool) (x:real) (h:real)) =
      ((real_lt:real->real->bool) (x:real) (h:real) /\
       (real_lt:real->real->bool) (x:real) (right:real)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MIN_GT]),5;
      ((real_lt:real->real->bool) (x:real) (right:real) /\
       (real_lt:real->real->bool) (x:real) (h:real) /\
       (ALL:(real->bool)->(real)list->bool)
       (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
       []) =
      (real_lt:real->real->bool) (x:real)
      ((real_min:real->real->real) (h:real)
      ((MINL:(real)list->real->real) [] (right:real))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MINL; MIN_GT]),5,6;
      !(h':real) (t':(real)list).
          ((real_lt:real->real->bool) (x:real) (right:real) /\
           (real_lt:real->real->bool) (x:real) (h:real) /\
           (ALL:(real->bool)->(real)list->bool)
           (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
           (t':(real)list)) =
          (real_lt:real->real->bool) (x:real)
          ((real_min:real->real->real) (h:real)
          ((MINL:(real)list->real->real) (t':(real)list) (right:real)))
          ==> ((real_lt:real->real->bool) (x:real) (right:real) /\
               (real_lt:real->real->bool) (x:real) (h:real) /\
               (ALL:(real->bool)->(real)list->bool)
               (\(r:real).
                    (real_lt:real->real->bool) (x:real) (r:real))
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))) =
              (real_lt:real->real->bool) (x:real)
              ((real_min:real->real->real) (h:real)
              ((MINL:(real)list->real->real)
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list))
              (right:real))) [8]
      proof
        let h' be real;
        let t' be (real)list;
        assume ((real_lt:real->real->bool) (x:real) (right:real) /\
                (real_lt:real->real->bool) (x:real) (h:real) /\
                (ALL:(real->bool)->(real)list->bool)
                (\(r:real).
                     (real_lt:real->real->bool) (x:real) (r:real))
                (t':(real)list)) =
               (real_lt:real->real->bool) (x:real)
               ((real_min:real->real->real) (h:real)
               ((MINL:(real)list->real->real) (t':(real)list)
               (right:real))) [9];
        ((real_lt:real->real->bool) (x:real) (right:real) /\
         (real_lt:real->real->bool) (x:real) (h:real) /\
         (real_lt:real->real->bool) (x:real) (h':real) /\
         (ALL:(real->bool)->(real)list->bool)
         (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
         (t':(real)list)) =
        ((real_lt:real->real->bool) (x:real) (h:real) /\
         (real_lt:real->real->bool) (x:real) (h':real) /\
         (real_lt:real->real->bool) (x:real)
         ((MINL:(real)list->real->real) (t':(real)list) (right:real))) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MIN_GT]),5,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MINL; MIN_GT]),5,9,10;
      !(t:(real)list).
          ((real_lt:real->real->bool) (x:real) (right:real) /\
           (real_lt:real->real->bool) (x:real) (h:real) /\
           (ALL:(real->bool)->(real)list->bool)
           (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
           (t:(real)list)) =
          (real_lt:real->real->bool) (x:real)
          ((real_min:real->real->real) (h:real)
          ((MINL:(real)list->real->real) (t:(real)list) (right:real))) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,7,8;
      ((real_lt:real->real->bool) (x:real) (right:real) /\
       (real_lt:real->real->bool) (x:real) (h:real) /\
       (ALL:(real->bool)->(real)list->bool)
       (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
       (t:(real)list)) =
      (real_lt:real->real->bool) (x:real)
      ((real_min:real->real->real) (h:real)
      ((MINL:(real)list->real->real) (t:(real)list) (right:real))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:real list"), (parse_term "t:real list"))),5,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MINL; ALL]),5,12;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Axioms                                                                *)
(* ---------------------------------------------------------------------- *)

let REAL_DENSE = Miz3_inline.prove
 (`!x y. x < y ==> ?z. x < z /\ z < y`,
  ("@binding:Examples/dlo.ml:238:4:REAL_DENSE:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (?(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)) [1]
proof
  let x y be real;
  assume (real_lt:real->real->bool) (x:real) (y:real) [2];
  (real_lt:real->real->bool) (x:real) (y:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)2))
      ((real_add:real->real->real) (x:real) (y:real)) /\
      (real_lt:real->real->bool)
      ((real_add:real->real->real) (x:real) (y:real))
      ((real_mul:real->real->real) (y:real) ((real_of_num:num->real)2)) [3]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool)
  ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)2))
  ((real_add:real->real->real) (x:real) (y:real)) /\
  (real_lt:real->real->bool)
  ((real_add:real->real->real) (x:real) (y:real))
  ((real_mul:real->real->real) (y:real) ((real_of_num:num->real)2)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,3;
  (real_lt:real->real->bool) (x:real)
  ((real_div:real->real->real)
   ((real_add:real->real->real) (x:real) (y:real))
  ((real_of_num:num->real)2)) /\
  (real_lt:real->real->bool)
  ((real_div:real->real->real)
   ((real_add:real->real->real) (x:real) (y:real))
  ((real_of_num:num->real)2))
  (y:real) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(x + y) / &2")),2,5;
|miz}));;

let REAL_LT_EXISTS = Miz3_inline.prove(`!x. ?y. x < y`,
  ("@binding:Examples/dlo.ml:244:4:REAL_LT_EXISTS:0", {miz|!(x:real). ?(y:real). (real_lt:real->real->bool) (x:real) (y:real) [1]
proof
  let x be real;
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) [2]
    by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "x + &1")),2;
|miz}));;

let REAL_GT_EXISTS = Miz3_inline.prove(`!x. ?y. y < x`,
  ("@binding:Examples/dlo.ml:249:4:REAL_GT_EXISTS:0", {miz|!(x:real). ?(y:real). (real_lt:real->real->bool) (y:real) (x:real) [1]
proof
  let x be real;
  (real_lt:real->real->bool)
  ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
  (x:real) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "x - &1")),2;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  lfn_dlo                                                               *)
(* ---------------------------------------------------------------------- *)

let LFN_DLO_CONV =
  PURE_REWRITE_CONV[
    REAL_ARITH `~(s < t) <=> ((s = t) \/ (t < s))`;
    REAL_ARITH `~(s = t) <=> (s < t \/ t < s)`;
  ];;

(* ------------------------------------------------------------------------- *)
(* Proforma theorems to support the main inference step.                     *)
(* ------------------------------------------------------------------------- *)

let PROFORMA_LEFT = Miz3_inline.prove
 (`!l ls. (?x. ALL (\l. l < x) (CONS l ls)) <=> T`,
  ("@binding:Examples/dlo.ml:268:4:PROFORMA_LEFT:0", {miz|!(l:real) (ls:(real)list).
    (?(x:real).
         (ALL:(real->bool)->(real)list->bool)
         (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
         ((CONS:real->(real)list->(real)list) (l:real) (ls:(real)list))) =
    (T:bool) [1]
proof
  !(l:real) (ls:(real)list).
      ?(x:real).
          (real_lt:real->real->bool)
          ((MAXL:(real)list->real->real) (ls:(real)list) (l:real))
          (x:real) [2] by MESON_TAC [REAL_LT_EXISTS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL_LT_LEMMA]),2;
|miz}));;

let PROFORMA_RIGHT = Miz3_inline.prove
 (`!r rs. (?x. ALL (\r. x < r) (CONS r rs)) <=> T`,
  ("@binding:Examples/dlo.ml:272:4:PROFORMA_RIGHT:0", {miz|!(r:real) (rs:(real)list).
    (?(x:real).
         (ALL:(real->bool)->(real)list->bool)
         (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
         ((CONS:real->(real)list->(real)list) (r:real) (rs:(real)list))) =
    (T:bool) [1]
proof
  !(r:real) (rs:(real)list).
      ?(x:real).
          (real_lt:real->real->bool) (x:real)
          ((MINL:(real)list->real->real) (rs:(real)list) (r:real)) [2]
    by MESON_TAC [REAL_GT_EXISTS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL_GT_LEMMA]),2;
|miz}));;

let PROFORMA_BOTH = Miz3_inline.prove
 (`!l ls r rs.
        (?x. ALL (\l. l < x) (CONS l ls) /\ ALL (\r. x < r) (CONS r rs)) <=>
        ALL (\l. ALL (\r. l < r) (CONS r rs)) (CONS l ls)`,
  ("@binding:Examples/dlo.ml:276:4:PROFORMA_BOTH:0", {miz|!(l:real) (ls:(real)list) (r:real) (rs:(real)list).
    (?(x:real).
         (ALL:(real->bool)->(real)list->bool)
         (\(l:real). (real_lt:real->real->bool) (l:real) (x:real))
         ((CONS:real->(real)list->(real)list) (l:real) (ls:(real)list)) /\
         (ALL:(real->bool)->(real)list->bool)
         (\(r:real). (real_lt:real->real->bool) (x:real) (r:real))
         ((CONS:real->(real)list->(real)list) (r:real) (rs:(real)list))) =
    (ALL:(real->bool)->(real)list->bool)
    (\(l:real).
         (ALL:(real->bool)->(real)list->bool)
         (\(r:real). (real_lt:real->real->bool) (l:real) (r:real))
         ((CONS:real->(real)list->(real)list) (r:real) (rs:(real)list)))
    ((CONS:real->(real)list->(real)list) (l:real) (ls:(real)list)) [1]
proof
  !(l:real) (ls:(real)list) (r:real) (rs:(real)list).
      (?(x:real).
           (real_lt:real->real->bool)
           ((MAXL:(real)list->real->real) (ls:(real)list) (l:real))
           (x:real) /\
           (real_lt:real->real->bool) (x:real)
           ((MINL:(real)list->real->real) (rs:(real)list) (r:real))) =
      (real_lt:real->real->bool)
      ((MAXL:(real)list->real->real) (ls:(real)list) (l:real))
      ((MINL:(real)list->real->real) (rs:(real)list) (r:real)) [2]
    by MESON_TAC [REAL_DENSE; REAL_LT_TRANS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL_LT_LEMMA; ALL_GT_LEMMA]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deal with ?x. <conjunction of strict inequalities all involving x>        *)
(* ------------------------------------------------------------------------- *)

let mk_rlist = let ty = `:real` in fun x -> mk_list(x,ty);;

let expand_all = PURE_REWRITE_RULE
  [ALL; BETA_THM; GSYM CONJ_ASSOC; TAUT `a /\ T <=> a`];;

let DLO_EQ_CONV fm =
  let x,p = dest_exists fm in
  let xl,xr = partition (fun t -> rand t = x) (conjuncts p) in
  let lefts = map lhand xl and rights = map rand xr in
  let th1 =
    if lefts = [] then SPECL [hd rights; mk_rlist(tl rights)] PROFORMA_RIGHT
    else if rights = [] then SPECL [hd lefts; mk_rlist(tl lefts)] PROFORMA_LEFT
    else SPECL [hd lefts; mk_rlist(tl lefts); hd rights; mk_rlist(tl rights)]
               PROFORMA_BOTH in
  let th2 = CONV_RULE (LAND_CONV(GEN_ALPHA_CONV x)) (expand_all th1) in
  let p' = snd(dest_exists(lhand(concl th2))) in
  let th3 = MK_EXISTS x (CONJ_ACI_RULE(mk_eq(p,p'))) in
  TRANS th3 th2;;

(* ------------------------------------------------------------------------- *)
(* Deal with general ?x. <conjunction of atoms>                              *)
(* ------------------------------------------------------------------------- *)

let eq_triv_conv =
  let pth_triv = Miz3_inline.prove
   (`((?x. x = x) <=> T) /\
     ((?x. x = t) <=> T) /\
     ((?x. t = x) <=> T) /\
     ((?x. (x = t) /\ P x) <=> P t) /\
     ((?x. (t = x) /\ P x) <=> P t)`,
    ("@binding:Examples/dlo.ml:311:17:__miz3_local_11111:0", {miz|parameter P be ?143669->bool;
parameter t be ?143669;
(?(x:?143617). (x:?143617) = (x:?143617)) = (T:bool) /\
(?(x:?143669). (x:?143669) = (t:?143669)) = (T:bool) /\
(?(x:?143669). (t:?143669) = (x:?143669)) = (T:bool) /\
(?(x:?143669).
     (x:?143669) = (t:?143669) /\ (P:?143669->bool) (x:?143669)) =
(P:?143669->bool) (t:?143669) /\
(?(x:?143669).
     (t:?143669) = (x:?143669) /\ (P:?143669->bool) (x:?143669)) =
(P:?143669->bool) (t:?143669) [1] by MESON_TAC [];
|miz})) in
  GEN_REWRITE_CONV I [pth_triv]

and eq_refl_conv =
  let pth_refl = Miz3_inline.prove
   (`(?x. (x = x) /\ P x) <=> (?x. P x)`,
    ("@binding:Examples/dlo.ml:321:17:__miz3_local_11367:0", {miz|parameter P be ?143687->bool;
(?(x:?143687).
     (x:?143687) = (x:?143687) /\ (P:?143687->bool) (x:?143687)) =
(?(x:?143687). (P:?143687->bool) (x:?143687)) [1] by MESON_TAC [];
|miz})) in
  GEN_REWRITE_CONV I [pth_refl]

and lt_refl_conv =
  GEN_REWRITE_CONV DEPTH_CONV
   [REAL_LT_REFL; AND_CLAUSES; EXISTS_SIMP];;

let rec DLOBASIC_CONV fm =
  try let x,p = dest_exists fm in
      let cjs = conjuncts p in
      try let eq = find (fun e -> is_eq e && (lhs e = x || rhs e = x)) cjs in
          let cjs' = eq::setify(subtract cjs [eq]) in
          let p' = list_mk_conj cjs' in
          let th1 = MK_EXISTS x (CONJ_ACI_RULE(mk_eq(p,p'))) in
          let fm' = rand(concl th1) in
          try TRANS th1 (eq_triv_conv fm') with Failure _ ->
          TRANS th1 ((eq_refl_conv THENC DLOBASIC_CONV) fm')
      with Failure _ ->
          if mem (mk_lt x x) cjs then lt_refl_conv fm
          else DLO_EQ_CONV fm
  with Failure _ -> (print_qterm fm; failwith "dlobasic");;

(* ------------------------------------------------------------------------- *)
(* Overall quantifier elimination.                                           *)
(* ------------------------------------------------------------------------- *)

let AFN_DLO_CONV vars =
  PURE_REWRITE_CONV[
    REAL_ARITH `s <= t <=> ~(t < s)`;
    REAL_ARITH `s >= t <=> ~(s < t)`;
    REAL_ARITH `s > t <=> t < s`
  ];;

let dest_binop_op tm =
  try
    let f,r = dest_comb tm in
    let op,l = dest_comb f in
      (l,r,op)
  with Failure _ -> failwith "dest_binop_op";;

let forall_thm = Miz3_inline.prove(`!P. (!x. P x) <=> ~ (?x. ~ P x)`,("@binding:Examples/dlo.ml:363:4:forall_thm:0", {miz|!(P:?143706->bool).
    (!(x:?143706). (P:?143706->bool) (x:?143706)) =
    ~(?(x:?143706). ~(P:?143706->bool) (x:?143706)) [1] by MESON_TAC [];
|miz}))
and or_exists_conv = PURE_REWRITE_CONV[OR_EXISTS_THM]
and triv_exists_conv = REWR_CONV EXISTS_SIMP
and push_exists_conv = REWR_CONV RIGHT_EXISTS_AND_THM
and not_tm = `(~)`
and or_tm = `(\/)`
and t_tm = `T`
and f_tm = `F`;;

let LIFT_QELIM_CONV afn_conv nfn_conv qfn_conv =
  let rec qelift_conv vars fm =
    if fm = t_tm || fm = f_tm then REFL fm
    else if is_neg fm then
      let thm1 = qelift_conv vars (dest_neg fm) in
        MK_COMB(REFL not_tm,thm1)
    else if is_conj fm || is_disj fm || is_imp fm || is_iff fm then
      let (p,q,op) = dest_binop_op fm in
      let thm1 = qelift_conv vars p in
      let thm2 = qelift_conv vars q in
        MK_COMB(MK_COMB((REFL op),thm1),thm2)
    else if is_forall fm then
      let (x,p) = dest_forall fm in
      let nex_thm = BETA_RULE (ISPEC (mk_abs(x,p)) forall_thm) in
      let elim_thm = qelift_conv vars (mk_exists(x,mk_neg p)) in
        TRANS nex_thm (MK_COMB (REFL not_tm,elim_thm))
    else if is_exists fm then
      let (x,p) = dest_exists fm in
      let thm1 = qelift_conv (x::vars) p in
      let thm1a = MK_EXISTS x thm1 in
      let thm2 = nfn_conv (rhs(concl thm1)) in
      let thm2a = MK_EXISTS x thm2 in
      let djs = disjuncts (rhs (concl thm2)) in
      let djthms = map (qelim x vars) djs in
      let thm3 = end_itlist
        (fun thm1 thm2 -> MK_COMB(MK_COMB (REFL or_tm,thm1),thm2)) djthms in
      let split_ex_thm = GSYM (or_exists_conv (lhs (concl thm3))) in
      let thm3a = TRANS split_ex_thm thm3 in
        TRANS (TRANS thm1a thm2a) thm3a
    else
      afn_conv vars fm
  and qelim x vars p =
    let cjs = conjuncts p in
    let ycjs,ncjs = partition (mem x o frees) cjs in
    if ycjs = [] then triv_exists_conv(mk_exists(x,p))
    else if ncjs = [] then qfn_conv vars (mk_exists(x,p)) else
    let th1 = CONJ_ACI_RULE
     (mk_eq(p,mk_conj(list_mk_conj ncjs,list_mk_conj ycjs))) in
    let th2 = CONV_RULE (RAND_CONV push_exists_conv) (MK_EXISTS x th1) in
    let t1,t2 = dest_comb (rand(concl th2)) in
    TRANS th2 (AP_TERM t1 (qfn_conv vars t2)) in
  fun fm -> ((qelift_conv (frees fm)) THENC QE_SIMPLIFY_CONV) fm;;

let QELIM_DLO_CONV =
  (LIFT_QELIM_CONV AFN_DLO_CONV ((CNNF_CONV LFN_DLO_CONV) THENC DNF_CONV)
    (fun v -> DLOBASIC_CONV)) THENC (REWRITE_CONV[]);;

(* ---------------------------------------------------------------------- *)
(*  Test                                                                  *)
(* ---------------------------------------------------------------------- *)

let tests = [
  `!x y. ?z. z < x /\ z < y`;
  `?z. x < x /\ z < y`;
  `?z. x < z /\ z < y`;
  `!x. x < a ==> x < b`;
  `!a b. (!x. (x < a) <=> (x < b)) <=> (a = b)`; (* long time *)
  `!x. ?y. x < y`;
  `!x y z. x < y /\ y < z ==> x < z`;
  `!x y. x < y \/ (x = y) \/ y < x`;
  `!x y. x < y \/ (x = y) \/ y < x`;
  `?x y. x < y /\ y < x`;
  `!x y. ?z. z < x /\ x < y`;
  `!x y. ?z. z < x /\ z < y`;
  `!x y. x < y ==> ?z. x < z /\ z < y`;
  `!x y. ~(x = y) ==> ?u. u < x /\ (y < u \/ x < y)`;
  `?x. x = x:real`;
  `?x.(x = x) /\ (x = y)`;
  `?z. x < z /\ z < y`;
  `?z. x <= z /\ z <= y`;
  `?z. x < z /\ z <= y`;
  `!x y z. ?u. u < x /\ u < y /\ u < z`;
  `!y. x < y /\ y < z ==> w < z`;
  `!x y . x < y`;
  `?z. z < x /\ x < y`;
  `!a b. (!x. x < a ==> x < b) <=> (a <= b)`;
  `!x. x < a ==> x < b`;
  `!x. x < a ==> x <= b`;
  `!a b. ?x. ~(x = a) \/ ~(x = b) \/ (a = b:real)`;
  `!x y. x <= y \/ x > y`;
  `!x y. x <= y \/ x < y`
];;

map (time QELIM_DLO_CONV) tests;;
