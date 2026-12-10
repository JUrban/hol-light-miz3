(Miz3_inline.theorem "@binding:Tutorial/Propositional_logic.ml:1:0:__miz3_expression_1_0:0" {miz|parameter internal output input_a input_b be bool;
(~(input_a:bool) ==> (internal:bool) = (T:bool)) /\
(~(input_b:bool) ==> (output:bool) = (internal:bool)) /\
((input_a:bool) ==> (output:bool) = (F:bool)) /\
((input_b:bool) ==> (output:bool) = (F:bool))
==> (output:bool) = ~((input_a:bool) \/ (input_b:bool)) [1] by ACCEPT_TAC (TAUT
  (parse_term
     "(~input_a ==> (internal <=> T)) /\\\n  (~input_b ==> (output <=> internal)) /\\\n  (input_a ==> (output <=> F)) /\\\n  (input_b ==> (output <=> F))\n  ==> (output <=> ~(input_a \\/ input_b))"));
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/Propositional_logic.ml:8:0:__miz3_expression_8_0:0" {miz|parameter m n p q r a s b t d h c v e w u x i l g k f j o1 i1 o2 i2 o3 i3 be bool;
((i1:bool) /\ (i2:bool)) = (a:bool) /\
((i1:bool) /\ (i3:bool)) = (b:bool) /\
((i2:bool) /\ (i3:bool)) = (c:bool) /\
((i1:bool) /\ (c:bool)) = (d:bool) /\
((m:bool) /\ (r:bool)) = (e:bool) /\
((m:bool) /\ (w:bool)) = (f:bool) /\
((n:bool) /\ (w:bool)) = (g:bool) /\
((p:bool) /\ (w:bool)) = (h:bool) /\
((q:bool) /\ (w:bool)) = (i:bool) /\
((s:bool) /\ (x:bool)) = (j:bool) /\
((t:bool) /\ (x:bool)) = (k:bool) /\
((v:bool) /\ (x:bool)) = (l:bool) /\
((i1:bool) \/ (i2:bool)) = (m:bool) /\
((i1:bool) \/ (i3:bool)) = (n:bool) /\
((i1:bool) \/ (q:bool)) = (p:bool) /\
((i2:bool) \/ (i3:bool)) = (q:bool) /\
((i3:bool) \/ (a:bool)) = (r:bool) /\
((a:bool) \/ (w:bool)) = (s:bool) /\
((b:bool) \/ (w:bool)) = (t:bool) /\
((d:bool) \/ (h:bool)) = (u:bool) /\
((c:bool) \/ (w:bool)) = (v:bool) /\
~(e:bool) = (w:bool) /\
~(u:bool) = (x:bool) /\
((i:bool) \/ (l:bool)) = (o1:bool) /\
((g:bool) \/ (k:bool)) = (o2:bool) /\
((f:bool) \/ (j:bool)) = (o3:bool)
==> (o1:bool) = ~(i1:bool) /\
    (o2:bool) = ~(i2:bool) /\
    (o3:bool) = ~(i3:bool) [1] by ACCEPT_TAC (TAUT
  (parse_term
     "(i1 /\\ i2 <=> a) /\\\n (i1 /\\ i3 <=> b) /\\\n (i2 /\\ i3 <=> c) /\\\n (i1 /\\ c <=> d) /\\\n (m /\\ r <=> e) /\\\n (m /\\ w <=> f) /\\\n (n /\\ w <=> g) /\\\n (p /\\ w <=> h) /\\\n (q /\\ w <=> i) /\\\n (s /\\ x <=> j) /\\\n (t /\\ x <=> k) /\\\n (v /\\ x <=> l) /\\\n (i1 \\/ i2 <=> m) /\\\n (i1 \\/ i3 <=> n) /\\\n (i1 \\/ q <=> p) /\\\n (i2 \\/ i3 <=> q) /\\\n (i3 \\/ a <=> r) /\\\n (a \\/ w <=> s) /\\\n (b \\/ w <=> t) /\\\n (d \\/ h <=> u) /\\\n (c \\/ w <=> v) /\\\n (~e <=> w) /\\\n (~u <=> x) /\\\n (i \\/ l <=> o1) /\\\n (g \\/ k <=> o2) /\\\n (f \\/ j <=> o3)\n ==> (o1 <=> ~i1) /\\ (o2 <=> ~i2) /\\ (o3 <=> ~i3)"));
|miz});;
