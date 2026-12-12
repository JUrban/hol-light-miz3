(* ========================================================================= *)
(* Permutations, both general and specifically on finite sets.               *)
(* ========================================================================= *)

parse_as_infix("permutes",(12,"right"));;

let permutes = new_definition
 `p permutes s <=> (!x. ~(x IN s) ==> p(x) = x) /\ (!y. ?!x. p x = y)`;;

(* ------------------------------------------------------------------------- *)
(* Inverse function (on whole universe).                                     *)
(* ------------------------------------------------------------------------- *)

let inverse = new_definition
 `inverse(f) = \y. @x. f x = y`;;

let SURJECTIVE_INVERSE = Miz3_inline.prove
 (`!f. (!y. ?x. f x = y) <=> !y. f(inverse f y) = y`,
  ("@binding:Library/permutations.ml:17:4:SURJECTIVE_INVERSE:0", {miz|!(f:?143006->?143003). ((forall y. exists x. f x = y) <=> (forall y. f (inverse f y) = y)) by (REWRITE_TAC [SURJECTIVE_RIGHT_INVERSE; inverse] THEN MESON_TAC []);
|miz}));;

let SURJECTIVE_INVERSE_o = Miz3_inline.prove
 (`!f. (!y. ?x. f x = y) <=> (f o inverse f = I)`,
  ("@binding:Library/permutations.ml:21:4:SURJECTIVE_INVERSE_o:0", {miz|!(f:?143040->?143041). ((forall y. exists x. f x = y) <=> f o inverse f = I) by REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM; SURJECTIVE_INVERSE];
|miz}));;

let INJECTIVE_INVERSE = Miz3_inline.prove
 (`!f. (!x x'. f x = f x' ==> x = x') <=> !x. inverse f (f x) = x`,
  ("@binding:Library/permutations.ml:25:4:INJECTIVE_INVERSE:0", {miz|!(f:?143078->?143059). ((forall x x'. f x = f x' ==> x = x') <=>
(forall x. inverse f (f x) = x)) by MESON_TAC [inverse];
|miz}));;

let INJECTIVE_INVERSE_o = Miz3_inline.prove
 (`!f. (!x x'. f x = f x' ==> x = x') <=> (inverse f o f = I)`,
  ("@binding:Library/permutations.ml:29:4:INJECTIVE_INVERSE_o:0", {miz|!(f:?143115->?143096). ((forall x x'. f x = f x' ==> x = x') <=> inverse f o f = I) by REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM; INJECTIVE_INVERSE];
|miz}));;

let INVERSE_UNIQUE_o = Miz3_inline.prove
 (`!f g. f o g = I /\ g o f = I ==> inverse f = g`,
  ("@binding:Library/permutations.ml:33:4:INVERSE_UNIQUE_o:0", {miz|!(f:?143146->?143137) g. (f o g = I /\ g o f = I ==> inverse f = g) by (REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM] THEN MESON_TAC [INJECTIVE_INVERSE; SURJECTIVE_INVERSE]);
|miz}));;

let INVERSE_I = Miz3_inline.prove
 (`inverse I = I`,
  ("@binding:Library/permutations.ml:38:4:INVERSE_I:0", {miz|(inverse :(?143161->?143161)->?143161->?143161) I = I
proof
  (I :?143161->?143161) o (I :?143161->?143161) = (I :?143161->?143161) /\
  (I :?143161->?143161) o (I :?143161->?143161) = (I :?143161->?143161) [sufficient] by REWRITE_TAC [I_O_ID];
qed by MATCH_MP_TAC INVERSE_UNIQUE_o, sufficient;
|miz}));;

let INVERSE_UNIQUE_ALT = Miz3_inline.prove
 (`!(f:A->A) g. (!x. f(g x) = x) /\ (!x. g(f x) = x)
                ==> inverse f = g`,
  ("@binding:Library/permutations.ml:42:4:INVERSE_UNIQUE_ALT:0", {miz|!(f:A->A) g. ((forall x. f (g x) = x) /\ (forall x. g (f x) = x) ==> inverse f = g)
proof
  let f g be A->A;
  assume (forall x. f (g x) = x) /\ (forall x. g (f x) = x) [hyp];
  now [sufficient2]
    let y be A;
    thus (@x'. f x' = y) = g y
    proof
      now [sufficient4]
        let x be A;
        thus (\x'. f x' = y) x <=> x = g y
        proof
          (\x'. f x' = y) x ==> x = g y [forward] by ASM_MESON_TAC [], hyp;
          x = g y ==> (\x'. f x' = y) x [backward] by ASM_MESON_TAC [], hyp;
        qed by EQ_TAC, forward, backward;
      end;
      forall y'. (\x'. f x' = y) y' <=> y' = g y [sufficient3] by X_GEN_TAC `x:A`, hyp, sufficient4;
    qed by MATCH_MP_TAC SELECT_UNIQUE, sufficient3;
  end;
  forall x. (@x'. f x' = x) = g x [sufficient] by X_GEN_TAC `y:A`, hyp, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; inverse], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transpositions.                                                           *)
(* ------------------------------------------------------------------------- *)

let swap = new_definition
 `swap(i,j) k = if k = i then j else if k = j then i else k`;;

let SWAP_REFL = Miz3_inline.prove
 (`!a. swap(a,a) = I`,
  ("@binding:Library/permutations.ml:56:4:SWAP_REFL:0", {miz|!(a:?143239). (swap (a,a) = I) by (REWRITE_TAC [FUN_EQ_THM; swap; I_THM] THEN MESON_TAC []);
|miz}));;

let SWAP_SYM = Miz3_inline.prove
 (`!a b. swap(a,b) = swap(b,a)`,
  ("@binding:Library/permutations.ml:60:4:SWAP_SYM:0", {miz|!(a:?143260) b. (swap (a,b) = swap (b,a)) by (REWRITE_TAC [FUN_EQ_THM; swap; I_THM] THEN MESON_TAC []);
|miz}));;

let SWAP_IDEMPOTENT = Miz3_inline.prove
 (`!a b. swap(a,b) o swap(a,b) = I`,
  ("@binding:Library/permutations.ml:64:4:SWAP_IDEMPOTENT:0", {miz|!(a:?143293) b. (swap (a,b) o swap (a,b) = I) by (REWRITE_TAC [FUN_EQ_THM; swap; o_THM; I_THM] THEN MESON_TAC []);
|miz}));;

let INVERSE_SWAP = Miz3_inline.prove
 (`!a b. inverse(swap(a,b)) = swap(a,b)`,
  ("@binding:Library/permutations.ml:68:4:INVERSE_SWAP:0", {miz|!(a:?143317) b. (inverse (swap (a,b)) = swap (a,b))
proof
  let a b be ?143317;
  swap (a,b) o swap (a,b) = I /\ swap (a,b) o swap (a,b) = I [sufficient] by REWRITE_TAC [SWAP_SYM; SWAP_IDEMPOTENT];
qed by MATCH_MP_TAC INVERSE_UNIQUE_o, sufficient;
|miz}));;

let SWAP_GALOIS = Miz3_inline.prove
 (`!a b x y. x = swap(a,b) y <=> y = swap(a,b) x`,
  ("@binding:Library/permutations.ml:73:4:SWAP_GALOIS:0", {miz|!(a:?143356) b x y. (x = swap (a,b) y <=> y = swap (a,b) x) by (REWRITE_TAC [swap] THEN MESON_TAC []);
|miz}));;

let SWAP_LEFT = Miz3_inline.prove
 (`!a b:A. swap(a,b) a = b`,
  ("@binding:Library/permutations.ml:77:4:SWAP_LEFT:0", {miz|!(a:A) b. (swap (a,b) a = b) by REWRITE_TAC [swap];
|miz}));;

let SWAP_RIGHT = Miz3_inline.prove
 (`!a b:A. swap(a,b) b = a`,
  ("@binding:Library/permutations.ml:81:4:SWAP_RIGHT:0", {miz|!(a:A) b. (swap (a,b) b = a) by (REWRITE_TAC [swap] THEN MESON_TAC []);
|miz}));;

let SWAP_OTHER = Miz3_inline.prove
 (`!a b x:A. ~(x = a) /\ ~(x = b) ==> swap(a,b) x = x`,
  ("@binding:Library/permutations.ml:85:4:SWAP_OTHER:0", {miz|!(a:A) b x. (~(x = a) /\ ~(x = b) ==> swap (a,b) x = x) by (REWRITE_TAC [swap] THEN MESON_TAC []);
|miz}));;

let SWAP_TRIPLE = Miz3_inline.prove
 (`!a b c:A. ~(a = b) /\ ~(b = c) /\ ~(a = c)
     ==> swap(a,b) o swap(b,c) o swap(a,b) = swap(a,c)`,
  ("@binding:Library/permutations.ml:89:4:SWAP_TRIPLE:0", {miz|(!(a :A).
 !b c.
     ~(a = b) /\ ~(b = c) /\ ~(a = c)
     ==> swap (a,b) o swap (b,c) o swap (a,b) = swap (a,c)) [1]
proof
  !b (a :A) c.
      ~((a :A) = b) /\ ~(b = c) /\ ~((a :A) = c)
      ==> swap ((a :A),b) o swap (b,c) o swap ((a :A),b) =
          swap ((a :A),c) [2]
  proof
    let b a c be A;
    ~(a = c)
    ==> ~(b = c)
    ==> ~(a = b)
    ==> swap (a,b) o swap (b,c) o swap (a,b) = swap (a,c) [3]
    proof
      assume ~(a = c) [4];
      assume ~(b = c) [5];
      assume ~(a = b) [6];
      ~(b = a) /\ ~(c = b) /\ ~(c = a) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,4;
      ~(c = a)
      ==> ~(c = b)
      ==> ~(b = a)
      ==> swap (a,b) o swap (b,c) o swap (a,b) = swap (a,c) [8]
      proof
        assume ~(c = a) [9];
        assume ~(c = b) [10];
        assume ~(b = a) [11];
        !x.
            (if (if (if x = a then b else if x = b then a else x) = b
                 then c
                 else if (if x = a then b else if x = b then a else x) =
                         c
                      then b
                      else if x = a then b else if x = b then a else x) =
                a then b
             else if (if (if x = a then b else if x = b then a else x) =
                         b
                      then c
                      else if (if x = a
                               then b
                               else if x = b then a else x) =
                              c
                           then b
                           else if x = a
                                then b
                                else if x = b then a else x) =
                     b then a
             else if (if x = a then b else if x = b then a else x) = b then c
             else if (if x = a then b else if x = b then a else x) = c then b
             else if x = a then b
             else if x = b then a
             else x) =
            (if x = a then c else if x = c then a else x) [12]
        proof
          let x be A;
          x = a
          ==> (if (if (if x = a then b else if x = b then a else x) = b
                   then c
                   else if (if x = a then b else if x = b then a else x) =
                           c
                        then b
                        else if x = a
                             then b
                             else if x = b then a else x) =
                  a then b
               else if (if (if x = a then b else if x = b then a else x) =
                           b
                        then c
                        else if (if x = a
                                 then b
                                 else if x = b then a else x) =
                                c
                             then b
                             else if x = a
                                  then b
                                  else if x = b then a else x) =
                       b then a
               else if (if x = a then b else if x = b then a else x) =
                       b then c
               else if (if x = a then b else if x = b then a else x) =
                       c then b
               else if x = a then b
               else if x = b then a
               else x) =
              (if x = a then c else if x = c then a else x) [13]
          proof
            assume x = a [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,10,9,14;
          ~(x = a)
          ==> (if (if (if x = a then b else if x = b then a else x) = b
                   then c
                   else if (if x = a then b else if x = b then a else x) =
                           c
                        then b
                        else if x = a
                             then b
                             else if x = b then a else x) =
                  a then b
               else if (if (if x = a then b else if x = b then a else x) =
                           b
                        then c
                        else if (if x = a
                                 then b
                                 else if x = b then a else x) =
                                c
                             then b
                             else if x = a
                                  then b
                                  else if x = b then a else x) =
                       b then a
               else if (if x = a then b else if x = b then a else x) =
                       b then c
               else if (if x = a then b else if x = b then a else x) =
                       c then b
               else if x = a then b
               else if x = b then a
               else x) =
              (if x = a then c else if x = c then a else x) [15]
          proof
            assume ~(x = a) [16];
            x = b
            ==> (if (if (if x = b then a else x) = b
                     then c
                     else if (if x = b then a else x) = c
                          then b
                          else if x = b then a else x) =
                    a then b
                 else if (if (if x = b then a else x) = b
                          then c
                          else if (if x = b then a else x) = c
                               then b
                               else if x = b then a else x) =
                         b then a
                 else if (if x = b then a else x) = b then c
                 else if (if x = b then a else x) = c then b
                 else if x = b then a
                 else x) =
                (if x = c then a else x) [17]
            proof
              assume x = b [18];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,10,9,16,18;
            ~(x = b)
            ==> (if (if (if x = b then a else x) = b
                     then c
                     else if (if x = b then a else x) = c
                          then b
                          else if x = b then a else x) =
                    a then b
                 else if (if (if x = b then a else x) = b
                          then c
                          else if (if x = b then a else x) = c
                               then b
                               else if x = b then a else x) =
                         b then a
                 else if (if x = b then a else x) = b then c
                 else if (if x = b then a else x) = c then b
                 else if x = b then a
                 else x) =
                (if x = c then a else x) [19]
            proof
              assume ~(x = b) [20];
              x = c
              ==> (if (if x = c then b else x) = a
                   then b
                   else if (if x = c then b else x) = b
                        then a
                        else if x = c then b else x) =
                  (if x = c then a else x) [21]
              proof
                assume x = c [22];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,10,9,16,20,22;
              ~(x = c)
              ==> (if (if x = c then b else x) = a
                   then b
                   else if (if x = c then b else x) = b
                        then a
                        else if x = c then b else x) =
                  (if x = c then a else x) [23]
              proof
                assume ~(x = c) [24];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,10,9,16,20,24;
              (if (if x = c then b else x) = a
               then b
               else if (if x = c then b else x) = b
                    then a
                    else if x = c then b else x) =
              (if x = c then a else x) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = c")),6,5,4,11,10,9,16,20,21,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,10,9,16,20,25;
            (if (if (if x = b then a else x) = b
                 then c
                 else if (if x = b then a else x) = c
                      then b
                      else if x = b then a else x) =
                a then b
             else if (if (if x = b then a else x) = b
                      then c
                      else if (if x = b then a else x) = c
                           then b
                           else if x = b then a else x) =
                     b then a
             else if (if x = b then a else x) = b then c
             else if (if x = b then a else x) = c then b
             else if x = b then a
             else x) =
            (if x = c then a else x) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = b")),6,5,4,11,10,9,16,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,10,9,16,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = a")),6,5,4,11,10,9,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; swap]),6,5,4,11,10,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(b:A = a) /\\ ~(c:A = b) /\\ ~(c:A = a)")
  STRIP_ASSUME_TAC),6,5,4,7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SWAP_TRIPLE_ALT = Miz3_inline.prove
 (`!a x y:A. ~(a = x) /\ ~(a = y) /\ ~(x = y)
     ==> swap(a,x) o swap(a,y) o swap(a,x) = swap(x,y)`,
  ("@binding:Library/permutations.ml:101:4:SWAP_TRIPLE_ALT:0", {miz|(!(a :A).
 !x y.
     ~(a = x) /\ ~(a = y) /\ ~(x = y)
     ==> swap (a,x) o swap (a,y) o swap (a,x) = swap (x,y)) [1]
proof
  let a x y be A;
  ~(x = y)
  ==> ~(a = y)
  ==> ~(a = x)
  ==> swap (a,x) o swap (a,y) o swap (a,x) = swap (x,y) [2]
  proof
    assume ~(x = y) [3];
    assume ~(a = y) [4];
    assume ~(a = x) [5];
    ~(x = a) /\ ~(y = a) /\ ~(y = x) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,4,3;
    ~(y = x)
    ==> ~(y = a)
    ==> ~(x = a)
    ==> swap (a,x) o swap (a,y) o swap (a,x) = swap (x,y) [7]
    proof
      assume ~(y = x) [8];
      assume ~(y = a) [9];
      assume ~(x = a) [10];
      !z.
          (if (if (if z = a then x else if z = x then a else z) = a
               then y
               else if (if z = a then x else if z = x then a else z) =
                       y
                    then a
                    else if z = a then x else if z = x then a else z) =
              a then x
           else if (if (if z = a then x else if z = x then a else z) =
                       a
                    then y
                    else if (if z = a
                             then x
                             else if z = x then a else z) =
                            y
                         then a
                         else if z = a
                              then x
                              else if z = x then a else z) =
                   x then a
           else if (if z = a then x else if z = x then a else z) = a then y
           else if (if z = a then x else if z = x then a else z) = y then a
           else if z = a then x
           else if z = x then a
           else z) =
          (if z = x then y else if z = y then x else z) [11]
      proof
        let z be A;
        z = a
        ==> (if (if (if z = a then x else if z = x then a else z) = a
                 then y
                 else if (if z = a then x else if z = x then a else z) =
                         y
                      then a
                      else if z = a then x else if z = x then a else z) =
                a then x
             else if (if (if z = a then x else if z = x then a else z) =
                         a
                      then y
                      else if (if z = a
                               then x
                               else if z = x then a else z) =
                              y
                           then a
                           else if z = a
                                then x
                                else if z = x then a else z) =
                     x then a
             else if (if z = a then x else if z = x then a else z) = a then y
             else if (if z = a then x else if z = x then a else z) = y then a
             else if z = a then x
             else if z = x then a
             else z) =
            (if z = x then y else if z = y then x else z) [12]
        proof
          assume z = a [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,13;
        ~(z = a)
        ==> (if (if (if z = a then x else if z = x then a else z) = a
                 then y
                 else if (if z = a then x else if z = x then a else z) =
                         y
                      then a
                      else if z = a then x else if z = x then a else z) =
                a then x
             else if (if (if z = a then x else if z = x then a else z) =
                         a
                      then y
                      else if (if z = a
                               then x
                               else if z = x then a else z) =
                              y
                           then a
                           else if z = a
                                then x
                                else if z = x then a else z) =
                     x then a
             else if (if z = a then x else if z = x then a else z) = a then y
             else if (if z = a then x else if z = x then a else z) = y then a
             else if z = a then x
             else if z = x then a
             else z) =
            (if z = x then y else if z = y then x else z) [14]
        proof
          assume ~(z = a) [15];
          z = x
          ==> (if (if (if z = x then a else z) = a
                   then y
                   else if (if z = x then a else z) = y
                        then a
                        else if z = x then a else z) =
                  a then x
               else if (if (if z = x then a else z) = a
                        then y
                        else if (if z = x then a else z) = y
                             then a
                             else if z = x then a else z) =
                       x then a
               else if (if z = x then a else z) = a then y
               else if (if z = x then a else z) = y then a
               else if z = x then a
               else z) =
              (if z = x then y else if z = y then x else z) [16]
          proof
            assume z = x [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,15,17;
          ~(z = x)
          ==> (if (if (if z = x then a else z) = a
                   then y
                   else if (if z = x then a else z) = y
                        then a
                        else if z = x then a else z) =
                  a then x
               else if (if (if z = x then a else z) = a
                        then y
                        else if (if z = x then a else z) = y
                             then a
                             else if z = x then a else z) =
                       x then a
               else if (if z = x then a else z) = a then y
               else if (if z = x then a else z) = y then a
               else if z = x then a
               else z) =
              (if z = x then y else if z = y then x else z) [18]
          proof
            assume ~(z = x) [19];
            z = y
            ==> (if (if z = y then a else z) = a
                 then x
                 else if (if z = y then a else z) = x
                      then a
                      else if z = y then a else z) =
                (if z = y then x else z) [20]
            proof
              assume z = y [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,15,19,21;
            ~(z = y)
            ==> (if (if z = y then a else z) = a
                 then x
                 else if (if z = y then a else z) = x
                      then a
                      else if z = y then a else z) =
                (if z = y then x else z) [22]
            proof
              assume ~(z = y) [23];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,15,19,23;
            (if (if z = y then a else z) = a
             then x
             else if (if z = y then a else z) = x
                  then a
                  else if z = y then a else z) =
            (if z = y then x else z) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = y")),5,4,3,10,9,8,15,19,20,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,15,19,24;
          (if (if (if z = x then a else z) = a
               then y
               else if (if z = x then a else z) = y
                    then a
                    else if z = x then a else z) =
              a then x
           else if (if (if z = x then a else z) = a
                    then y
                    else if (if z = x then a else z) = y
                         then a
                         else if z = x then a else z) =
                   x then a
           else if (if z = x then a else z) = a then y
           else if (if z = x then a else z) = y then a
           else if z = x then a
           else z) =
          (if z = x then y else if z = y then x else z) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = x")),5,4,3,10,9,8,15,16,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,15,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = a")),5,4,3,10,9,8,12,14;
      !x'.
          (if (if (if x' = a then x else if x' = x then a else x') = a
               then y
               else if (if x' = a then x else if x' = x then a else x') =
                       y
                    then a
                    else if x' = a then x else if x' = x then a else x') =
              a then x
           else if (if (if x' = a then x else if x' = x then a else x') =
                       a
                    then y
                    else if (if x' = a
                             then x
                             else if x' = x then a else x') =
                            y
                         then a
                         else if x' = a
                              then x
                              else if x' = x then a else x') =
                   x then a
           else if (if x' = a then x else if x' = x then a else x') = a then y
           else if (if x' = a then x else if x' = x then a else x') = y then a
           else if x' = a then x
           else if x' = x then a
           else x') =
          (if x' = x then y else if x' = y then x else x') [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A")),5,4,3,10,9,8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; swap]),5,4,3,10,9,8,26;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(x:A = a) /\\ ~(y:A = a) /\\ ~(y:A = x)")
  STRIP_ASSUME_TAC),5,4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let INVOLUTION_SIZE_2_IS_SWAP = Miz3_inline.prove
 (`!(s:A->bool) (p:A->A).
        (!x. x IN s ==> p x IN s) /\
        (!x. x IN s ==> p(p x) = x) /\
        {x | x IN s /\ ~(p x = x)} HAS_SIZE 2
        ==> ?a b. a IN s /\ b IN s /\ ~(a = b) /\
                  !x. x IN s ==> p x = swap(a,b) x`,
  ("@binding:Library/permutations.ml:113:4:INVOLUTION_SIZE_2_IS_SWAP:0", {miz|!(s:A->bool) p. ((forall x. x IN s ==> p x IN s) /\
(forall x. x IN s ==> p (p x) = x) /\
{x | x IN s /\ ~(p x = x)} HAS_SIZE 2
==> (exists a b.
         a IN s /\
         b IN s /\
         ~(a = b) /\
         (forall x. x IN s ==> p x = swap (a,b) x)))
proof
  let s be A->bool;
  let p be A->A;
  assume (forall x. x IN s ==> p x IN s) /\
  (forall x. x IN s ==> p (p x) = x) /\
  {x | x IN s /\ ~(p x = x)} HAS_SIZE 2 [hyp];
  forall x. x IN s ==> p x IN s [part] by MESON_TAC, hyp;
  forall x. x IN s ==> p (p x) = x [part2] by MESON_TAC, hyp;
  {x | x IN s /\ ~(p x = x)} HAS_SIZE 2 [part3] by MESON_TAC, hyp;
  now [sufficient2]
    let a a' be A;
    thus ~(a = a') /\ {x | x IN s /\ ~(p x = x)} = {a, a'}
    ==> a IN s /\
        a' IN s /\
        ~(a = a') /\
        (forall x. x IN s ==> p x = swap (a,a') x) by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; swap] THEN ASM SET_TAC []), part, part2;
  end;
  (exists a a'. ~(a = a') /\ {x | x IN s /\ ~(p x = x)} = {a, a'})
  ==> (exists a b.
           a IN s /\
           b IN s /\
           ~(a = b) /\
           (forall x. x IN s ==> p x = swap (a,b) x)) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), part, part2, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (CONV_RULE HAS_SIZE_CONV)), part, part2, part3, sufficient;
|miz}));;

let INVOLUTION_MOVES_2_IS_SWAP = Miz3_inline.prove
 (`!(s:A->bool) (p:A->A).
     FINITE s /\
     (!x. x IN s ==> p x IN s) /\
     (!x. x IN s ==> p(p x) = x) /\
     CARD {x | x IN s /\ ~(p x = x)} = 2
     ==> ?(a:A) (b:A). a IN s /\ b IN s /\ ~(a = b) /\
                       !x. x IN s ==> p x = swap(a,b) x`,
  ("@binding:Library/permutations.ml:126:4:INVOLUTION_MOVES_2_IS_SWAP:0", {miz|!(s:A->bool) p. (FINITE s /\
(forall x. x IN s ==> p x IN s) /\
(forall x. x IN s ==> p (p x) = x) /\
CARD {x | x IN s /\ ~(p x = x)} = 2
==> (exists a b.
         a IN s /\
         b IN s /\
         ~(a = b) /\
         (forall x. x IN s ==> p x = swap (a,b) x)))
proof
  let s be A->bool;
  let p be A->A;
  assume FINITE s /\
  (forall x. x IN s ==> p x IN s) /\
  (forall x. x IN s ==> p (p x) = x) /\
  CARD {x | x IN s /\ ~(p x = x)} = 2 [hyp];
  (forall x. x IN s ==> p x IN s) /\
  (forall x. x IN s ==> p (p x) = x) /\
  {x | x IN s /\ ~(p x = x)} HAS_SIZE 2 [sufficient] by ASM_SIMP_TAC [HAS_SIZE; FINITE_RESTRICT], hyp;
qed by MATCH_MP_TAC INVOLUTION_SIZE_2_IS_SWAP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic consequences of the definition.                                     *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_IN_IMAGE = Miz3_inline.prove
 (`!p s x. p permutes s ==> (p(x) IN s <=> x IN s)`,
  ("@binding:Library/permutations.ml:141:4:PERMUTES_IN_IMAGE:0", {miz|!(p:?143882->?143882) s x. (p permutes s ==> (p x IN s <=> x IN s)) by (REWRITE_TAC [permutes] THEN MESON_TAC []);
|miz}));;

let PERMUTES_IMAGE = Miz3_inline.prove
 (`!p s. p permutes s ==> IMAGE p s = s`,
  ("@binding:Library/permutations.ml:145:4:PERMUTES_IMAGE:0", {miz|!(p:?143897->?143897) s. (p permutes s ==> IMAGE p s = s) by (REWRITE_TAC [permutes; EXTENSION; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let PERMUTES_INJECTIVE = Miz3_inline.prove
 (`!p s. p permutes s ==> !x y. p(x) = p(y) <=> x = y`,
  ("@binding:Library/permutations.ml:149:4:PERMUTES_INJECTIVE:0", {miz|!(p:?143934->?143934) s. (p permutes s ==> (forall x y. p x = p y <=> x = y)) by (REWRITE_TAC [permutes] THEN MESON_TAC []);
|miz}));;

let PERMUTES_SURJECTIVE = Miz3_inline.prove
 (`!p s. p permutes s ==> !y. ?x. p(x) = y`,
  ("@binding:Library/permutations.ml:153:4:PERMUTES_SURJECTIVE:0", {miz|!(p:?143959->?143959) s. (p permutes s ==> (forall y. exists x. p x = y)) by (REWRITE_TAC [permutes] THEN MESON_TAC []);
|miz}));;

let PERMUTES_INVERSES_o = Miz3_inline.prove
 (`!p s. p permutes s ==> p o inverse(p) = I /\ inverse(p) o p = I`,
  ("@binding:Library/permutations.ml:157:4:PERMUTES_INVERSES_o:0", {miz|!(p:?144002->?144002) s. (p permutes s ==> p o inverse p = I /\ inverse p o p = I)
proof
  (!(p :?144002->?144002).
   forall s.
       p permutes s
       ==> (forall y. exists x. p x = y) /\
           (forall x x'. p x = p x' ==> x = x')) [sufficient] by (REWRITE_TAC [permutes] THEN MESON_TAC []);
qed by REWRITE_TAC [GSYM INJECTIVE_INVERSE_o; GSYM SURJECTIVE_INVERSE_o], sufficient;
|miz}));;

let PERMUTES_INVERSES = Miz3_inline.prove
 (`!p s. p permutes s
         ==> (!x. p(inverse p x) = x) /\ (!x. inverse p (p x) = x)`,
  ("@binding:Library/permutations.ml:162:4:PERMUTES_INVERSES:0", {miz|!(p:?144042->?144042) s. (p permutes s
==> (forall x. p (inverse p x) = x) /\ (forall x. inverse p (p x) = x))
proof
  let p be ?144042->?144042;
  let s be ?144042->bool;
  p o inverse p = I /\ inverse p o p = I
  ==> (forall x. p (inverse p x) = x) /\ (forall x. inverse p (p x) = x) [sufficient] by REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM];
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP PERMUTES_INVERSES_o)), sufficient;
|miz}));;

let PERMUTES_SUBSET = Miz3_inline.prove
 (`!p s t. p permutes s /\ s SUBSET t ==> p permutes t`,
  ("@binding:Library/permutations.ml:168:4:PERMUTES_SUBSET:0", {miz|!(p:?144062->?144062) s t. (p permutes s /\ s SUBSET t ==> p permutes t) by (REWRITE_TAC [permutes; SUBSET] THEN MESON_TAC []);
|miz}));;

let PERMUTES_EMPTY = Miz3_inline.prove
 (`!p. p permutes {} <=> p = I`,
  ("@binding:Library/permutations.ml:172:4:PERMUTES_EMPTY:0", {miz|!(p:?144083->?144083). (p permutes {} <=> p = I) by (REWRITE_TAC [FUN_EQ_THM; I_THM; permutes; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let PERMUTES_SING = Miz3_inline.prove
 (`!p a.  p permutes {a} <=> p = I`,
  ("@binding:Library/permutations.ml:176:4:PERMUTES_SING:0", {miz|!(p:?144105->?144105) a. (p permutes {a} <=> p = I) by (REWRITE_TAC [FUN_EQ_THM; I_THM; permutes; IN_SING] THEN MESON_TAC []);
|miz}));;

let PERMUTES_UNIV = Miz3_inline.prove
 (`!p. p permutes UNIV <=> !y:A. ?!x. p x = y`,
  ("@binding:Library/permutations.ml:180:4:PERMUTES_UNIV:0", {miz|!p. (p permutes (:A) <=> (forall y. existsunique x. p x = y)) by REWRITE_TAC [permutes; IN_UNIV];
|miz}));;

let PERMUTES_INVERSE_EQ = Miz3_inline.prove
 (`!p s. p permutes s ==> !x y. inverse p y = x <=> p x = y`,
  ("@binding:Library/permutations.ml:184:4:PERMUTES_INVERSE_EQ:0", {miz|!(p:?144160->?144160) s. (p permutes s ==> (forall x y. inverse p y = x <=> p x = y)) by (REWRITE_TAC [permutes; inverse] THEN MESON_TAC []);
|miz}));;

let PERMUTES_SWAP = Miz3_inline.prove
 (`!a b s. a IN s /\ b IN s ==> swap(a,b) permutes s`,
  ("@binding:Library/permutations.ml:188:4:PERMUTES_SWAP:0", {miz|!(a:?144192) b s. (a IN s /\ b IN s ==> swap (a,b) permutes s) by (REWRITE_TAC [permutes; swap] THEN MESON_TAC []);
|miz}));;

let PERMUTES_SUPERSET = Miz3_inline.prove
 (`!p s t. p permutes s /\ (!x. x IN (s DIFF t) ==> p(x) = x)
           ==> p permutes t`,
  ("@binding:Library/permutations.ml:192:4:PERMUTES_SUPERSET:0", {miz|!(p:?144228->?144228) s t. (p permutes s /\ (forall x. x IN s DIFF t ==> p x = x) ==> p permutes t) by (REWRITE_TAC [permutes; IN_DIFF] THEN MESON_TAC []);
|miz}));;

let PERMUTES_BIJECTIONS = Miz3_inline.prove
 (`!p q. (!x. x IN s ==> p x IN s) /\ (!x. ~(x IN s) ==> p x = x) /\
         (!x. x IN s ==> q x IN s) /\ (!x. ~(x IN s) ==> q x = x) /\
         (!x. p(q x) = x) /\ (!x. q(p x) = x)
         ==> p permutes s`,
  ("@binding:Library/permutations.ml:197:4:PERMUTES_BIJECTIONS:0", {miz|parameter s be ?144327->bool;
forall p q.
    (forall x. x IN s ==> p x IN s) /\
    (forall x. ~(x IN s) ==> p x = x) /\
    (forall x. x IN s ==> q x IN s) /\
    (forall x. ~(x IN s) ==> q x = x) /\
    (forall x. p (q x) = x) /\
    (forall x. q (p x) = x)
    ==> p permutes s by (REWRITE_TAC [permutes] THEN MESON_TAC []);
|miz}));;

let PERMUTES_INVERSE_FUNCTION = Miz3_inline.prove
 (`!s p:A->A.
        p permutes s <=>
        ?q. (!x. ~(x IN s) ==> p x = x) /\
            (!x. x IN s ==> p x IN s) /\
            (!x. x IN s ==> p(q x) = x /\ q(p x) = x)`,
  ("@binding:Library/permutations.ml:204:4:PERMUTES_INVERSE_FUNCTION:0", {miz|!s (p :A->A).
    ((p :A->A) permutes s) =
    (?q.
         (!x. ~(x IN s) ==> (p :A->A) x = x) /\
         (!x. x IN s ==> (p :A->A) x IN s) /\
         (!x. x IN s ==> (p :A->A) (q x) = x /\ q ((p :A->A) x) = x)) [1]
proof
  let s be A->bool;
  let p be A->A;
  p permutes s
  ==> (?q.
           (!x. ~(x IN s) ==> p x = x) /\
           (!x. x IN s ==> p x IN s) /\
           (!x. x IN s ==> p (q x) = x /\ q (p x) = x)) [2]
  proof
    assume p permutes s [3];
    (!x. ~(x IN s) ==> p x = x) /\
    (!x. x IN s ==> p x IN s) /\
    (!x. x IN s ==> p (inverse p x) = x /\ inverse p (p x) = x) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [permutes; PERMUTES_INVERSES]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "inverse p:A->A")),3,4;
  !q.
      (!x. x IN s ==> p (q x) = x /\ q (p x) = x)
      ==> (!x. x IN s ==> p x IN s)
      ==> (!x. ~(x IN s) ==> p x = x)
      ==> p permutes s [5]
  proof
    let q be A->A;
    assume !x. x IN s ==> p (q x) = x /\ q (p x) = x [6];
    assume !x. x IN s ==> p x IN s [7];
    assume !x. ~(x IN s) ==> p x = x [8];
    !x. ?!x'. p x' = x [9]
    proof
      let x be A;
      x IN s ==> (?x'. p x' = x /\ (!y. p y = x ==> y = x')) [10]
      proof
        assume x IN s [11];
        p (q x) = x /\ (!y. p y = x ==> y = q x) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(q:A->A) x")),8,7,6,11,12;
      ~(x IN s) ==> (?x'. p x' = x /\ (!y. p y = x ==> y = x')) [13]
      proof
        assume ~(x IN s) [14];
        p x = x /\ (!y. p y = x ==> y = x) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:A")),8,7,6,14,15;
      ?x'. p x' = x /\ (!y. p y = x ==> y = x') [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN s")),8,7,6,10,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),8,7,6,16;
    !y. ?!x. p x = y [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:A")),8,7,6,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [permutes; SUBSET; FORALL_IN_IMAGE]),8,7,6,17;
  (?q.
       (!x. ~(x IN s) ==> p x = x) /\
       (!x. x IN s ==> p x IN s) /\
       (!x. x IN s ==> p (q x) = x /\ q (p x) = x))
  ==> p permutes s [18] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,18;
|miz}));;

let PERMUTES_ALT = Miz3_inline.prove
 (`!(p:A->A) s.
        p permutes s <=>
        (!x. x IN s ==> p x IN s) /\
        (!x. ~(x IN s) ==> p x = x) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)`,
  ("@binding:Library/permutations.ml:219:4:PERMUTES_ALT:0", {miz|!(p:A->A) s. (p permutes s <=>
(forall x. x IN s ==> p x IN s) /\
(forall x. ~(x IN s) ==> p x = x) /\
(forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)))
proof
  let p be A->A;
  let s be A->bool;
  (forall x. ~(x IN s) ==> p x = x) /\
  (forall y. existsunique x. p x = y)
  ==> (forall x. x IN s ==> p x IN s) /\
      (forall x. ~(x IN s) ==> p x = x) /\
      (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [forward] by (SIMP_TAC [] THEN MESON_TAC []);
  (forall x. x IN s ==> p x IN s) /\
  (forall x. ~(x IN s) ==> p x = x) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
  ==> (forall x. ~(x IN s) ==> p x = x) /\
      (forall y. existsunique x. p x = y) [backward]
  proof
    (forall x. x IN s ==> p x IN s) /\
    (forall x. ~(x IN s) ==> p x = x) /\
    (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y))
    ==> (forall y. existsunique x. p x = y) [sufficient2]
    proof
      assume (forall x. x IN s ==> p x IN s) /\
      (forall x. ~(x IN s) ==> p x = x) /\
      (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [hyp];
      exists s.
          (forall y. ~(y IN s) ==> (existsunique x. p x = y)) /\
          (forall y. y IN s ==> (existsunique x. p x = y)) [sufficient3]
      proof
        take IMAGE p s;
      qed by (REWRITE_TAC [FORALL_IN_IMAGE] THEN ASM SET_TAC []), hyp;
    qed by MATCH_MP_TAC
      (MESON []
         `!s. (!y. ~(y IN s) ==> P y) /\ (!y. y IN s ==> P y) ==> !y. P y`), sufficient3;
  qed by SIMP_TAC [], sufficient2;
  (forall x. ~(x IN s) ==> p x = x) /\
  (forall y. existsunique x. p x = y) <=>
  (forall x. x IN s ==> p x IN s) /\
  (forall x. ~(x IN s) ==> p x = x) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [permutes], sufficient;
|miz}));;

let PERMUTES_RESTRICT_SET = Miz3_inline.prove
 (`!Q p s:A->bool.
        p permutes s /\ (!x. x IN s ==> (Q(p x) <=> Q x))
        ==> (\i. if Q i then p i else i) permutes {x | x IN s /\ Q x}`,
  ("@binding:Library/permutations.ml:232:4:PERMUTES_RESTRICT_SET:0", {miz|!(Q:A->bool) p s. (p permutes s /\ (forall x. x IN s ==> (Q (p x) <=> Q x))
==> (\i. if Q i then p i else i) permutes {x | x IN s /\ Q x}) by (REWRITE_TAC [PERMUTES_ALT] THEN SET_TAC []);
|miz}));;

let PERMUTES_RESTRICT = Miz3_inline.prove
 (`!Q p s:A->bool.
        p permutes s /\ (!x. x IN s ==> (Q(p x) <=> Q x))
        ==> (\i. if Q i then p i else i) permutes s`,
  ("@binding:Library/permutations.ml:238:4:PERMUTES_RESTRICT:0", {miz|!(Q:A->bool) p s. (p permutes s /\ (forall x. x IN s ==> (Q (p x) <=> Q x))
==> (\i. if Q i then p i else i) permutes s) by (REWRITE_TAC [PERMUTES_ALT] THEN SET_TAC []);
|miz}));;

let PERMUTES_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(p:A->A) (q:B->B) s t.
        p permutes s /\ q permutes t
        ==> (\(i,j). if i IN s /\ j IN t then p i,q j else i,j)
            permutes (s CROSS t)`,
  ("@binding:Library/permutations.ml:244:4:PERMUTES_CARTESIAN_PRODUCT:0", {miz|!(p:A->A) (q:B->B) s t. (p permutes s /\ q permutes t
==> (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) permutes
    s CROSS t)
proof
  forall p q s t.
      ((!(x :A). ~(x IN s) ==> p x = x) /\
       (forall y.
            (?(x :A). p x = y) /\
            (!(x :A). forall x'. p x = y /\ p x' = y ==> x = x'))) /\
      (!(x :B). ~(x IN t) ==> q x = x) /\
      (forall y.
           (?(x :B). q x = y) /\
           (!(x :B). forall x'. q x = y /\ q x' = y ==> x = x'))
      ==> (forall p1 p2.
               ~(p1 IN s /\ p2 IN t)
               ==> (if p1 IN s /\ p2 IN t
                    then p p1,q p2 = p1,p2
                    else true)) /\
          (forall p1 p2.
               (exists p1' p2'.
                    if p1' IN s /\ p2' IN t
                    then p p1',q p2' = p1,p2
                    else p1',p2' = p1,p2) /\
               (forall p1' p2' p1'' p2''.
                    (if p1' IN s /\ p2' IN t
                     then p p1',q p2' = p1,p2
                     else p1',p2' = p1,p2) /\
                    (if p1'' IN s /\ p2'' IN t
                     then p p1'',q p2'' = p1,p2
                     else p1'',p2'' = p1,p2)
                    ==> p1' = p1'' /\ p2' = p2'')) [sufficient4] by (REWRITE_TAC [PAIR_EQ] THEN MESON_TAC []);
  forall p q s t.
      ((!(x :A). ~(x IN s) ==> p x = x) /\
       (forall y.
            (?(x :A). p x = y) /\
            (!(x :A). forall x'. p x = y /\ p x' = y ==> x = x'))) /\
      (!(x :B). ~(x IN t) ==> q x = x) /\
      (forall y.
           (?(x :B). q x = y) /\
           (!(x :B). forall x'. q x = y /\ q x' = y ==> x = x'))
      ==> (forall p1 p2.
               ~(p1 IN s /\ p2 IN t)
               ==> (if p1 IN s /\ p2 IN t
                    then (=) (p p1,q p2)
                    else (=) (p1,p2))
                   (p1,p2)) /\
          (forall p1 p2.
               (exists p1' p2'.
                    (if p1' IN s /\ p2' IN t
                     then (=) (p p1',q p2')
                     else (=) (p1',p2'))
                    (p1,p2)) /\
               (forall p1' p2' p1'' p2''.
                    (if p1' IN s /\ p2' IN t
                     then (=) (p p1',q p2')
                     else (=) (p1',p2'))
                    (p1,p2) /\
                    (if p1'' IN s /\ p2'' IN t
                     then (=) (p p1'',q p2'')
                     else (=) (p1'',p2''))
                    (p1,p2)
                    ==> p1' = p1'' /\ p2' = p2'')) [sufficient3] by REWRITE_TAC [COND_RATOR], sufficient4;
  forall p q s t.
      ((!(x :A). ~(x IN s) ==> p x = x) /\
       (forall y.
            (?(x :A). p x = y) /\
            (!(x :A). forall x'. p x = y /\ p x' = y ==> x = x'))) /\
      (!(x :B). ~(x IN t) ==> q x = x) /\
      (forall y.
           (?(x :B). q x = y) /\
           (!(x :B). forall x'. q x = y /\ q x' = y ==> x = x'))
      ==> (forall p1 p2.
               ~(p1 IN s /\ p2 IN t)
               ==> (if p1 IN s /\ p2 IN t then p p1,q p2 else p1,p2) =
                   p1,p2) /\
          (forall p1 p2.
               (exists p1' p2'.
                    (if p1' IN s /\ p2' IN t
                     then p p1',q p2'
                     else p1',p2') =
                    p1,p2) /\
               (forall p1' p2' p1'' p2''.
                    (if p1' IN s /\ p2' IN t
                     then p p1',q p2'
                     else p1',p2') =
                    p1,p2 /\
                    (if p1'' IN s /\ p2'' IN t
                     then p p1'',q p2''
                     else p1'',p2'') =
                    p1,p2
                    ==> p1' = p1'' /\ p2' = p2'')) [sufficient2] by REWRITE_TAC [COND_RAND], sufficient3;
  forall p q s t.
      ((!(x :A). ~(x IN s) ==> p x = x) /\
       (forall y.
            (?(x :A). p x = y) /\
            (!(x :A). forall x'. p x = y /\ p x' = y ==> x = x'))) /\
      (!(x :B). ~(x IN t) ==> q x = x) /\
      (forall y.
           (?(x :B). q x = y) /\
           (!(x :B). forall x'. q x = y /\ q x' = y ==> x = x'))
      ==> (forall x.
               ~(x IN s CROSS t)
               ==> (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) x =
                   x) /\
          (forall y.
               (exists x.
                    (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) x =
                    y) /\
               (forall x x'.
                    (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) x =
                    y /\
                    (\(i,j). if i IN s /\ j IN t then p i,q j else i,j)
                    x' =
                    y
                    ==> x = x')) [sufficient] by REWRITE_TAC [FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; IN_CROSS], sufficient2;
qed by REWRITE_TAC [permutes; EXISTS_UNIQUE_THM], sufficient;
|miz}));;

let PERMUTES_TRANSFER_BIJECTIONS = Miz3_inline.prove
 (`!(f:A->B) f' p s t.
        (!x. f'(f x) = x) /\ (!y. f(f' y) = y) /\
        (!x. x IN s ==> f x IN t) /\
        (!y. y IN t ==> f' y IN s)
        ==> ((f' o p o f) permutes s <=> p permutes t)`,
  ("@binding:Library/permutations.ml:254:4:PERMUTES_TRANSFER_BIJECTIONS:0", {miz|!(f:A->B) f' p s t. ((forall x. f' (f x) = x) /\
(forall y. f (f' y) = y) /\
(forall x. x IN s ==> f x IN t) /\
(forall y. y IN t ==> f' y IN s)
==> (f' o p o f permutes s <=> p permutes t)) by (REWRITE_TAC [permutes; o_THM] THEN MESON_TAC []);
|miz}));;

let PERMUTES_TRANSFER = Miz3_inline.prove
 (`!(f:A->B) p q s.
        p permutes s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        (!x. x IN s ==> q(f x) = f(p x)) /\
        (!y. ~(y IN IMAGE f s) ==> q y = y)
        ==> q permutes (IMAGE f s)`,
  ("@binding:Library/permutations.ml:262:4:PERMUTES_TRANSFER:0", {miz|!(f:A->B) p q s. (p permutes s /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
(forall x. x IN s ==> q (f x) = f (p x)) /\
(forall y. ~(y IN IMAGE f s) ==> q y = y)
==> q permutes IMAGE f s) by (SIMP_TAC [PERMUTES_ALT] THEN SET_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Swap conjugation and triple swaps                                         *)
(* ------------------------------------------------------------------------- *)

(* Conjugating a swap by a permutation gives a swap of the images: *)
(* sigma o swap(a,b) o sigma^{-1} = swap(sigma a, sigma b)         *)

let SWAP_CONJUGATE = Miz3_inline.prove
 (`!(p:A->A) s a b. p permutes s
     ==> p o swap(a,b) o inverse p = swap(p a, p b)`,
  ("@binding:Library/permutations.ml:278:4:SWAP_CONJUGATE:0", {miz|(!(p :A->A).
 !s a b. p permutes s ==> p o swap (a,b) o inverse p = swap (p a,p b)) [1]
proof
  !s a b (p :A->A).
      (p :A->A) permutes s
      ==> (p :A->A) o swap (a,b) o inverse (p :A->A) =
          swap ((p :A->A) a,(p :A->A) b) [2]
  proof
    let s be A->bool;
    let a b be A;
    let p be A->A;
    assume p permutes s [3];
    inverse p o p = I
    ==> p o inverse p = I
    ==> p o swap (a,b) o inverse p = swap (p a,p b) [4]
    proof
      assume inverse p o p = I [5];
      assume p o inverse p = I [6];
      p o inverse p = I ==> (!y. p (inverse p y) = y) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM]),3,5;
      !y. p (inverse p y) = y [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "(p:A->A) o inverse p = I")),3,6,5,7;
      (!y. p (inverse p y) = y)
      ==> p o swap (a,b) o inverse p = swap (p a,p b) [9]
      proof
        assume !y. p (inverse p y) = y [10];
        inverse p o p = I ==> (!y. inverse p (p y) = y) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM]),3,6,10;
        !y. inverse p (p y) = y [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "inverse (p:A->A) o p = I")),3,6,5,10,11;
        (!y. inverse p (p y) = y)
        ==> p o swap (a,b) o inverse p = swap (p a,p b) [13]
        proof
          assume !y. inverse p (p y) = y [14];
          !x. p (swap (a,b) (inverse p x)) = swap (p a,p b) x [15]
          proof
            let x be A;
            x = p a ==> p (swap (a,b) (inverse p x)) = swap (p a,p b) x [16]
            proof
              assume x = p a [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SWAP_LEFT]),3,6,5,10,14,17;
            ~(x = p a)
            ==> p (swap (a,b) (inverse p x)) = swap (p a,p b) x [18]
            proof
              assume ~(x = p a) [19];
              x = p b
              ==> p (swap (a,b) (inverse p x)) = swap (p a,p b) x [20]
              proof
                assume x = p b [21];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SWAP_RIGHT]),3,6,5,10,14,19,21;
              ~(x = p b)
              ==> p (swap (a,b) (inverse p x)) = swap (p a,p b) x [22]
              proof
                assume ~(x = p b) [23];
                p (inverse p x) = p a ==> F [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,5,10,14,19,23;
                ~(inverse p x = a) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(p:A->A)")))),3,6,5,10,14,19,23,24;
                p (inverse p x) = p b ==> F [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,5,10,14,19,23;
                ~(inverse p x = b) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(p:A->A)")))),3,6,5,10,14,19,23,26;
                ~(inverse p x = a) /\ ~(inverse p x = b) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,5,10,14,19,23,25,27;
                ~(inverse p x = b)
                ==> ~(inverse p x = a)
                ==> p (swap (a,b) (inverse p x)) = swap (p a,p b) x [29]
                proof
                  assume ~(inverse p x = b) [30];
                  assume ~(inverse p x = a) [31];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SWAP_OTHER]),3,6,5,10,14,19,23,31,30;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(inverse (p:A->A) (x:A) = a) /\\\n                 ~(inverse p x = b)")
  STRIP_ASSUME_TAC),3,6,5,10,14,19,23,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) = (p:A->A) b")),3,6,5,10,14,19,20,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) = (p:A->A) a")),3,6,5,10,14,16,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),3,6,5,10,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!y:A. inverse (p:A->A) (p y) = y") ASSUME_TAC),3,6,5,10,12,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!y:A. (p:A->A)(inverse p y) = y") ASSUME_TAC),3,6,5,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (MATCH_MP PERMUTES_INVERSES_o))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Group properties.                                                         *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_ID = Miz3_inline.prove
 (`!s:A->bool. (\x. x) permutes s`,
  ("@binding:Library/permutations.ml:312:4:PERMUTES_ID:0", {miz|forall s. (\(x :A). x) permutes s by (REWRITE_TAC [permutes] THEN MESON_TAC []);
|miz}));;

let PERMUTES_I = Miz3_inline.prove
 (`!s. I permutes s`,
  ("@binding:Library/permutations.ml:316:4:PERMUTES_I:0", {miz|!(s:?145031->bool). (I permutes s) by (REWRITE_TAC [permutes; I_THM] THEN MESON_TAC []);
|miz}));;

let PERMUTES_COMPOSE = Miz3_inline.prove
 (`!p q s. p permutes s /\ q permutes s ==> (q o p) permutes s`,
  ("@binding:Library/permutations.ml:320:4:PERMUTES_COMPOSE:0", {miz|!(p:?145051->?145051) q s. (p permutes s /\ q permutes s ==> q o p permutes s) by (REWRITE_TAC [permutes; o_THM] THEN METIS_TAC []);
|miz}));;

let PERMUTES_INVERSE = Miz3_inline.prove
 (`!p s. p permutes s ==> inverse(p) permutes s`,
  ("@binding:Library/permutations.ml:324:4:PERMUTES_INVERSE:0", {miz|!(p:?166104->?166104) s. (p permutes s ==> inverse p permutes s)
proof
  let p be ?166104->?166104;
  let s be ?166104->bool;
  assume p permutes s [hyp];
  forall x y. inverse p y = x <=> p x = y [fact] by MATCH_MP PERMUTES_INVERSE_EQ, hyp;
  p permutes s
  ==> (forall x y. inverse p y = x <=> p x = y)
  ==> inverse p permutes s [sufficient2] by (REWRITE_TAC [permutes] THEN MESON_TAC []);
  (forall x y. inverse p y = x <=> p x = y) ==> inverse p permutes s [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let PERMUTES_INVERSE_INVERSE = Miz3_inline.prove
 (`!p. p permutes s ==> inverse(inverse p) = p`,
  ("@binding:Library/permutations.ml:329:4:PERMUTES_INVERSE_INVERSE:0", {miz|parameter s be ?166120->bool;
forall p. p permutes s ==> inverse (inverse p) = p by (SIMP_TAC [FUN_EQ_THM] THEN MESON_TAC [PERMUTES_INVERSE_EQ; PERMUTES_INVERSE]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The number of permutations on a finite set.                               *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_INSERT_LEMMA = Miz3_inline.prove
 (`!p a:A s. p permutes (a INSERT s) ==> (swap(a,p(a)) o p) permutes s`,
  ("@binding:Library/permutations.ml:337:4:PERMUTES_INSERT_LEMMA:0", {miz|!(p:A->A) a s. (p permutes a INSERT s ==> swap (a,p a) o p permutes s)
proof
  let p be A->A;
  let a be A;
  let s be A->bool;
  assume p permutes a INSERT s [hyp];
  exists s'.
      swap (a,p a) o p permutes s' /\
      (forall x. x IN s' DIFF s ==> (swap (a,p a) o p) x = x) [sufficient]
  proof
    take a INSERT s;
    thus swap (a,p a) o p permutes a INSERT s by ASM_MESON_TAC [PERMUTES_SWAP; PERMUTES_IN_IMAGE; IN_INSERT; PERMUTES_COMPOSE], hyp;
    thus forall x. x IN a INSERT s DIFF s ==> (swap (a,p a) o p) x = x by (REWRITE_TAC [o_THM; swap; IN_INSERT; IN_DIFF] THEN ASM_MESON_TAC []), hyp;
  end;
qed by MATCH_MP_TAC PERMUTES_SUPERSET, sufficient;
|miz}));;

let PERMUTES_INSERT = Miz3_inline.prove
 (`{p:A->A | p permutes (a INSERT s)} =
        IMAGE (\(b,p). swap(a,b) o p)
              {(b,p) | b IN a INSERT s /\ p IN {p | p permutes s}}`,
  ("@binding:Library/permutations.ml:345:4:PERMUTES_INSERT:0", {miz|parameter a be A;
parameter s be A->bool;
{p | p permutes a INSERT s} =
IMAGE (\(b,p). swap (a,b) o p)
{b,p | b IN a INSERT s /\ p IN {p | p permutes s}}
proof
  now [sufficient2]
    let p be A->A;
    thus p IN {p | p permutes a INSERT s} <=>
    (exists p1 p2.
         p = swap (a,p1) o p2 /\
         p1 IN a INSERT s /\
         p2 IN {p | p permutes s})
    proof
      now [forward]
        assume p permutes a INSERT s [hyp];
        thus exists p1 p2. p = swap (a,p1) o p2 /\ p1 IN a INSERT s /\ p2 permutes s
        proof
          p = swap (a,p a) o swap (a,p a) o p /\
          p a IN a INSERT s /\
          swap (a,p a) o p permutes s [sufficient4] by (ASM_SIMP_TAC [SWAP_IDEMPOTENT; o_ASSOC; I_O_ID; PERMUTES_INSERT_LEMMA] THEN ASM_MESON_TAC [PERMUTES_IN_IMAGE; IN_INSERT]), hyp;
        qed by MAP_EVERY EXISTS_TAC
          [`(p:A->A) a`; `swap(a,p a) o (p:A->A)`], hyp, sufficient4;
      end;
      (exists p1 p2.
           p = swap (a,p1) o p2 /\ p1 IN a INSERT s /\ p2 permutes s)
      ==> p permutes a INSERT s [backward]
      proof
        now [sufficient6]
          let b be A;
          let q be A->A;
          thus p = swap (a,b) o q /\ b IN a INSERT s /\ q permutes s
          ==> p permutes a INSERT s
          proof
            assume p = swap (a,b) o q /\ b IN a INSERT s /\ q permutes s [hyp2];
            q permutes a INSERT s /\ swap (a,b) permutes a INSERT s [sufficient8]
            proof
              thus q permutes a INSERT s by ASM_MESON_TAC [PERMUTES_SUBSET; SUBSET; IN_INSERT], hyp2;
              thus swap (a,b) permutes a INSERT s
              proof
                a IN a INSERT s /\ b IN a INSERT s [sufficient9] by ASM_MESON_TAC [PERMUTES_IN_IMAGE; IN_INSERT], hyp2;
              qed by MATCH_MP_TAC PERMUTES_SWAP, sufficient9;
            end;
            swap (a,b) o q permutes a INSERT s [sufficient7] by MATCH_MP_TAC PERMUTES_COMPOSE, sufficient8;
          qed by ASM_REWRITE_TAC [], hyp2, sufficient7;
        end;
        forall p1 p2.
            p = swap (a,p1) o p2 /\ p1 IN a INSERT s /\ p2 permutes s
            ==> p permutes a INSERT s [sufficient5] by MAP_EVERY X_GEN_TAC [`b:A`; `q:A->A`], sufficient6;
      qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient5;
      p permutes a INSERT s <=>
      (exists p1 p2.
           p = swap (a,p1) o p2 /\ p1 IN a INSERT s /\ p2 permutes s) [sufficient3] by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [IN_ELIM_THM], sufficient3;
  end;
  forall x.
      x IN {p | p permutes a INSERT s} <=>
      (exists p1 p2.
           x = swap (a,p1) o p2 /\
           p1 IN a INSERT s /\
           p2 IN {p | p permutes s}) [sufficient] by X_GEN_TAC `p:A->A`, sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_ELIM_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM], sufficient;
|miz}));;

let HAS_SIZE_PERMUTATIONS = Miz3_inline.prove
 (`!s:A->bool n. s HAS_SIZE n ==> {p | p permutes s} HAS_SIZE (FACT n)`,
  ("@binding:Library/permutations.ml:364:4:HAS_SIZE_PERMUTATIONS:0", {miz|(!(s :A->bool).
 !n. s HAS_SIZE n ==> {p | p permutes s} HAS_SIZE FACT n) [1]
proof
  !n. 0 = n ==> SUC n = FACT n [2]
  proof
    let n be num;
    SUC 0 = FACT 0 [3] by CONV_TAC NUM_REDUCE_CONV;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),3;
  !a (s :A->bool).
      (!n.
           CARD (s :A->bool) = n
           ==> FINITE {p | p permutes (s :A->bool)} /\
               CARD {p | p permutes (s :A->bool)} = FACT n) /\
      ~(a IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!n.
               SUC (CARD (s :A->bool)) = n
               ==> FINITE {p | p permutes a INSERT (s :A->bool)} /\
                   CARD {p | p permutes a INSERT (s :A->bool)} = FACT n) [4]
  proof
    let a be A;
    let s be A->bool;
    FINITE s
    ==> ~(a IN s)
    ==> (!n. CARD s = n ==> {p | p permutes s} HAS_SIZE FACT n)
    ==> (!n. SUC (CARD s) = n ==> {p | p permutes a INSERT s} HAS_SIZE FACT n) [5]
    proof
      assume FINITE s [6];
      assume ~(a IN s) [7];
      assume !n. CARD s = n ==> {p | p permutes s} HAS_SIZE FACT n [8];
      !k.
          SUC (CARD s) = k
          ==> {p | p permutes a INSERT s} HAS_SIZE FACT k [9]
      proof
        let k be num;
        !b c q r.
            (b IN a INSERT s /\ q permutes s) /\
            (c IN a INSERT s /\ r permutes s) /\
            swap (a,b) o q = swap (a,c) o r
            ==> b = c /\ q = r [10]
        proof
          let b c be A;
          let q r be A->A;
          swap (a,b) o q = swap (a,c) o r
          ==> r permutes s
          ==> c IN a INSERT s
          ==> q permutes s
          ==> b IN a INSERT s
          ==> b = c /\ q = r [11]
          proof
            assume swap (a,b) o q = swap (a,c) o r [12];
            assume r permutes s [13];
            assume c IN a INSERT s [14];
            assume q permutes s [15];
            assume b IN a INSERT s [16];
            q a = a /\ r a = a [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [permutes]),8,7,6,16,15,14,13;
            (if q a = a then b else if q a = b then a else q a) =
            (if r a = a then c else if r a = c then a else r a)
            ==> c = b [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(q:A->A) a = a /\\ (r:A->A) a = a")
  (fun t -> SIMP_TAC [t])),8,7,6,16,15,14,13,17;
            (swap (a,b) o q) a = (swap (a,c) o r) a ==> c = b [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; swap]),8,7,6,16,15,14,13,18;
            c = b [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C AP_THM (parse_term "a:A")))),8,7,6,16,15,14,13,12,19;
            swap (a,b) o q = swap (a,b) o r ==> b = b /\ q = r [21]
            proof
              assume swap (a,b) o q = swap (a,b) o r [22];
              (\q. swap (a,b) o q) (swap (a,b) o q) =
              (\q. swap (a,b) o q) (swap (a,b) o r)
              ==> b = b /\ q = r [23]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SWAP_IDEMPOTENT; o_ASSOC; I_O_ID])),8,7,6,16,15,16,13;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "(\\q:A->A. swap(a:A,b) o q)")))),8,7,6,16,15,16,13,22,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "c:A = b") SUBST_ALL_TAC),8,7,6,16,15,14,13,12,20,21;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),8,7,6,11;
        !p1 p2 p1' p2'.
            (p1 IN a INSERT s /\ p2 permutes s) /\
            (p1' IN a INSERT s /\ p2' permutes s) /\
            swap (a,p1) o p2 = swap (a,p1') o p2'
            ==> p1 = p1' /\ p2 = p2' [24] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "b:A";
  parse_term "q:A->A";
  parse_term "c:A";
  parse_term "r:A->A"]),8,7,6,10;
        !x y.
            x IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
            y IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
            (\(b,p). swap (a,b) o p) x = (\(b,p). swap (a,b) o p) y
            ==> x = y [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; PAIR_EQ]),8,7,6,24;
        (!x y.
             x IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
             y IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
             (\(b,p). swap (a,b) o p) x = (\(b,p). swap (a,b) o p) y
             ==> x = y) /\
        {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} HAS_SIZE
        SUC (CARD s) * FACT (CARD s) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE_PRODUCT; HAS_SIZE; FINITE_INSERT; CARD_CLAUSES]),8,7,6,25;
        IMAGE (\(b,p). swap (a,b) o p)
        {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} HAS_SIZE
        SUC (CARD s) * FACT (CARD s) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),8,7,6,26;
        {p | p permutes a INSERT s} HAS_SIZE FACT (SUC (CARD s)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FACT; PERMUTES_INSERT]),8,7,6,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),8,7,6,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),8,7,6,9;
    (!n. CARD s = n ==> {p | p permutes s} HAS_SIZE FACT n) /\
    ~(a IN s) /\
    FINITE s
    ==> (!n. SUC (CARD s) = n ==> {p | p permutes a INSERT s} HAS_SIZE FACT n) [29]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HAS_SIZE]),29;
  !x (s :A->bool).
      (!n.
           CARD (s :A->bool) = n
           ==> FINITE {p | p permutes (s :A->bool)} /\
               CARD {p | p permutes (s :A->bool)} = FACT n) /\
      ~(x IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!n.
               SUC (CARD (s :A->bool)) = n
               ==> FINITE {p | p permutes x INSERT (s :A->bool)} /\
                   CARD {p | p permutes x INSERT (s :A->bool)} = FACT n) [30]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),4;
  (!n. 0 = n ==> SUC n = FACT n) /\
  (!x (s :A->bool).
       (!n.
            CARD (s :A->bool) = n
            ==> FINITE {p | p permutes (s :A->bool)} /\
                CARD {p | p permutes (s :A->bool)} = FACT n) /\
       ~(x IN (s :A->bool)) /\
       FINITE (s :A->bool)
       ==> (!n.
                SUC (CARD (s :A->bool)) = n
                ==> FINITE {p | p permutes x INSERT (s :A->bool)} /\
                    CARD {p | p permutes x INSERT (s :A->bool)} =
                    FACT n)) [31]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,30;
  (!n. 0 = n ==> (if (I :A->A) IN {} then n else SUC n) = FACT n) /\
  (!(x :A).
   !s.
       (!n.
            CARD s = n
            ==> FINITE {p | p permutes s} /\
                CARD {p | p permutes s} = FACT n) /\
       ~(x IN s) /\
       FINITE s
       ==> (!n.
                SUC (CARD s) = n
                ==> FINITE {p | p permutes x INSERT s} /\
                    CARD {p | p permutes x INSERT s} = FACT n)) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY]),31;
  (!n. 0 = n ==> FINITE {(I :A->A)} /\ CARD {(I :A->A)} = FACT n) /\
  (!(x :A).
   !s.
       (!n.
            CARD s = n
            ==> FINITE {p | p permutes s} /\
                CARD {p | p permutes s} = FACT n) /\
       ~(x IN s) /\
       FINITE s
       ==> (!n.
                SUC (CARD s) = n
                ==> FINITE {p | p permutes x INSERT s} /\
                    CARD {p | p permutes x INSERT s} = FACT n)) [33]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),32;
  (!n.
       CARD ({} :A->bool) = n
       ==> FINITE {p | p permutes ({} :A->bool)} /\
           CARD {p | p permutes ({} :A->bool)} = FACT n) /\
  (!(x :A).
   !s.
       (!n.
            CARD s = n
            ==> FINITE {p | p permutes s} /\
                CARD {p | p permutes s} = FACT n) /\
       ~(x IN s) /\
       FINITE s
       ==> (!n.
                CARD (x INSERT s) = n
                ==> FINITE {p | p permutes x INSERT s} /\
                    CARD {p | p permutes x INSERT s} = FACT n)) [34]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [PERMUTES_EMPTY; CARD_CLAUSES; SET_RULE (parse_term "{x | x = a} = {a}")]),33;
  (!(s :A->bool).
   FINITE s
   ==> (!n.
            CARD s = n
            ==> FINITE {p | p permutes s} /\
                CARD {p | p permutes s} = FACT n)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; IMP_CONJ; RIGHT_FORALL_IMP_THM]),35;
|miz}));;

let FINITE_PERMUTATIONS = Miz3_inline.prove
 (`!s. FINITE s ==> FINITE {p | p permutes s}`,
  ("@binding:Library/permutations.ml:387:4:FINITE_PERMUTATIONS:0", {miz|!(s:?166378->bool). (FINITE s ==> FINITE {p | p permutes s}) by MESON_TAC [HAS_SIZE_PERMUTATIONS; HAS_SIZE];
|miz}));;

let CARD_PERMUTATIONS = Miz3_inline.prove
 (`!s. FINITE s ==> CARD {p | p permutes s} = FACT(CARD s)`,
  ("@binding:Library/permutations.ml:391:4:CARD_PERMUTATIONS:0", {miz|!(s:?166404->bool). (FINITE s ==> CARD {p | p permutes s} = FACT (CARD s)) by MESON_TAC [HAS_SIZE; HAS_SIZE_PERMUTATIONS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alternative characterizations of permutation of finite set.               *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_FINITE_INJECTIVE = Miz3_inline.prove
 (`!s:A->bool p.
        FINITE s
        ==> (p permutes s <=>
             (!x. ~(x IN s) ==> p x = x) /\
             (!x. x IN s ==> p x IN s) /\
             (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y))`,
  ("@binding:Library/permutations.ml:399:4:PERMUTES_FINITE_INJECTIVE:0", {miz|(!(s :A->bool).
 !p.
     FINITE s
     ==> (p permutes s) =
         ((!x. ~(x IN s) ==> p x = x) /\
          (!x. x IN s ==> p x IN s) /\
          (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y))) [1]
proof
  (!(s :A->bool).
   !p.
       FINITE s
       ==> ((!x. ~(x IN s) ==> p x = x) /\ (!y. ?!x. p x = y)) =
           ((!x. ~(x IN s) ==> p x = x) /\
            (!x. x IN s ==> p x IN s) /\
            (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y))) [2]
  proof
    let s be A->bool;
    let p be A->A;
    assume FINITE s [3];
    (!x. ~(x IN s) ==> p x = x)
    ==> (!y. ?!x. p x = y) =
    ((!x. x IN s ==> p x IN s) /\
    (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)) [4]
    proof
      assume !x. ~(x IN s) ==> p x = x [5];
      (!y. ?!x. p x = y)
      ==> (!x. x IN s ==> p x IN s) /\
          (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,5;
      (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
      ==> (!x. x IN s ==> p x IN s)
      ==> (!y. ?!x. p x = y) [7]
      proof
        assume !x y. x IN s /\ y IN s /\ p x = p y ==> x = y [8];
        assume !x. x IN s ==> p x IN s [9];
        (!y. y IN s ==> (?x. x IN s /\ p x = y)) ==> (!y. ?!x. p x = y) [10]
        proof
          assume !y. y IN s ==> (?x. x IN s /\ p x = y) [11];
          !y. ?!x. p x = y [12]
          proof
            let y be A;
            y IN s ==> (?!x. p x = y) [13]
            proof
              assume y IN s [14];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,9,8,11,14;
            ~(y IN s) ==> (?!x. p x = y) [15]
            proof
              assume ~(y IN s) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,9,8,11,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN s")),3,5,9,8,11,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),3,5,9,8,11,12;
        (IMAGE p s SUBSET s
         ==> (!y. y IN s ==> (?x. x IN s /\ p x = y)) =
             (!x y. x IN s ==> y IN s ==> p x = p y ==> x = y))
        ==> (!y. ?!x. p x = y) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IMP_IMP; GSYM CONJ_ASSOC]),3,5,9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "p:A->A")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] SURJECTIVE_IFF_INJECTIVE)))),3,5,9,8,17;
      (!x. x IN s ==> p x IN s) /\
      (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
      ==> (!y. ?!x. p x = y) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),3,5,6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(p ==> (q <=> r)) ==> (p /\\ q <=> p /\\ r)"))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [permutes]),2;
|miz}));;

let PERMUTES_FINITE_SURJECTIVE = Miz3_inline.prove
 (`!s:A->bool p.
        FINITE s
        ==> (p permutes s <=>
             (!x. ~(x IN s) ==> p x = x) /\ (!x. x IN s ==> p x IN s) /\
             (!y. y IN s ==> ?x. x IN s /\ p x = y))`,
  ("@binding:Library/permutations.ml:415:4:PERMUTES_FINITE_SURJECTIVE:0", {miz|(!(s :A->bool).
 !p.
     FINITE s
     ==> (p permutes s) =
         ((!x. ~(x IN s) ==> p x = x) /\
          (!x. x IN s ==> p x IN s) /\
          (!y. y IN s ==> (?x. x IN s /\ p x = y)))) [1]
proof
  (!(s :A->bool).
   !p.
       FINITE s
       ==> ((!x. ~(x IN s) ==> p x = x) /\ (!y. ?!x. p x = y)) =
           ((!x. ~(x IN s) ==> p x = x) /\
            (!x. x IN s ==> p x IN s) /\
            (!y. y IN s ==> (?x. x IN s /\ p x = y)))) [2]
  proof
    let s be A->bool;
    let p be A->A;
    assume FINITE s [3];
    (!x. ~(x IN s) ==> p x = x)
    ==> (!y. ?!x. p x = y) =
    ((!x. x IN s ==> p x IN s) /\ (!y. y IN s ==> (?x. x IN s /\ p x = y))) [4]
    proof
      assume !x. ~(x IN s) ==> p x = x [5];
      (!y. ?!x. p x = y)
      ==> (!x. x IN s ==> p x IN s) /\
          (!y. y IN s ==> (?x. x IN s /\ p x = y)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,5;
      (!y. y IN s ==> (?x. x IN s /\ p x = y))
      ==> (!x. x IN s ==> p x IN s)
      ==> (!y. ?!x. p x = y) [7]
      proof
        assume !y. y IN s ==> (?x. x IN s /\ p x = y) [8];
        assume !x. x IN s ==> p x IN s [9];
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> (!y. ?!x. p x = y) [10]
        proof
          assume !x y. x IN s /\ y IN s /\ p x = p y ==> x = y [11];
          !y. ?!x. p x = y [12]
          proof
            let y be A;
            y IN s ==> (?!x. p x = y) [13]
            proof
              assume y IN s [14];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,9,8,11,14;
            ~(y IN s) ==> (?!x. p x = y) [15]
            proof
              assume ~(y IN s) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,9,8,11,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN s")),3,5,9,8,11,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),3,5,9,8,11,12;
        (IMAGE p s SUBSET s
         ==> (!y. y IN s ==> (?x. x IN s /\ p x = y)) =
             (!x y. x IN s ==> y IN s ==> p x = p y ==> x = y))
        ==> (!y. ?!x. p x = y) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IMP_IMP; GSYM CONJ_ASSOC]),3,5,9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "p:A->A")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ] SURJECTIVE_IFF_INJECTIVE)))),3,5,9,8,17;
      (!x. x IN s ==> p x IN s) /\
      (!y. y IN s ==> (?x. x IN s /\ p x = y))
      ==> (!y. ?!x. p x = y) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),3,5,6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(p ==> (q <=> r)) ==> (p /\\ q <=> p /\\ r)"))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [permutes]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Restriction of permutations to subsets                                    *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_PERMUTES_SUBSET = Miz3_inline.prove
 (`!s t (f:A->A).
    FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t
    ==> (\x. if x IN t then f x else x) permutes t`,
  ("@binding:Library/permutations.ml:434:4:RESTRICT_PERMUTES_SUBSET:0", {miz|!(s:A->bool) t f. (FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t
==> (\x. if x IN t then f x else x) permutes t)
proof
  let s t be A->bool;
  let f be A->A;
  assume FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t [hyp];
  forall x. ~(x IN t) ==> (if x IN t then f x else x) = x [branch]
  proof
    let x be A;
    assume ~(x IN t) [hyp2];
    now [first]
      assume x IN t [hyp3];
      thus f x = x by ASM_MESON_TAC [], hyp, hyp2, hyp3;
    end;
    x = x [second] by ASM_MESON_TAC [], hyp, hyp2;
  qed by COND_CASES_TAC, hyp, hyp2, first, second;
  forall x. x IN t ==> (if x IN t then f x else x) IN t [branch2]
  proof
    let x be A;
    assume x IN t [hyp4];
    f x IN t [first2] by ASM SET_TAC [], hyp, hyp4;
    f x IN t ==> f x IN t [second2] by SIMP_TAC [];
    f x IN t [sufficient4] by SUBGOAL_THEN `(f:A->A) x IN t` MP_TAC, hyp, hyp4, first2, second2;
  qed by ASM_REWRITE_TAC [], hyp, hyp4, sufficient4;
  forall x y.
      x IN t /\
      y IN t /\
      (if x IN t then f x else x) = (if y IN t then f y else y)
      ==> x = y [branch3]
  proof
    let x y be A;
    assume x IN t /\
    y IN t /\
    (if x IN t then f x else x) = (if y IN t then f y else y) [hyp5];
  qed by ASM_MESON_TAC [PERMUTES_INJECTIVE], hyp, hyp5;
  (forall x. ~(x IN t) ==> (if x IN t then f x else x) = x) /\
  (forall x. x IN t ==> (if x IN t then f x else x) IN t) /\
  (forall x y.
       x IN t /\
       y IN t /\
       (if x IN t then f x else x) = (if y IN t then f y else y)
       ==> x = y) [sufficient3] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
  (forall p.
       p permutes t <=>
       (forall x. ~(x IN t) ==> p x = x) /\
       (forall x. x IN t ==> p x IN t) /\
       (forall x y. x IN t /\ y IN t /\ p x = p y ==> x = y))
  ==> (\x. if x IN t then f x else x) permutes t [sufficient2] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, sufficient3;
  (forall p.
       FINITE t
       ==> (p permutes t <=>
            (forall x. ~(x IN t) ==> p x = x) /\
            (forall x. x IN t ==> p x IN t) /\
            (forall x y. x IN t /\ y IN t /\ p x = p y ==> x = y)))
  ==> (\x. if x IN t then f x else x) permutes t [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `t:A->bool` PERMUTES_FINITE_INJECTIVE), hyp, sufficient;
|miz}));;

(* Restriction of identity is identity *)
let RESTRICT_I = Miz3_inline.prove
 (`!t:A->bool. (\x. if x IN t then I x else x) = I`,
  ("@binding:Library/permutations.ml:454:4:RESTRICT_I:0", {miz|!t. (\(x :A). if x IN t then I x else x) = I [1]
proof
  let t be A->bool;
  !x. (if x IN t then x else x) = x [2]
  proof
    let x be A;
    x IN t ==> x = x [3]
    proof
      assume x IN t [4];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),4;
    ~(x IN t) ==> x = x [5]
    proof
      assume ~(x IN t) [6];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; I_THM]),2;
|miz}));;

(* Restriction of composition = composition of restrictions,
   when both permutations preserve the subset *)
let RESTRICT_COMPOSE = Miz3_inline.prove
 (`!s t (f:A->A) g.
    t SUBSET s /\ f permutes s /\ g permutes s /\
    IMAGE f t = t /\ IMAGE g t = t
    ==> (\x. if x IN t then (f o g) x else x) =
        (\x. if x IN t then f x else x) o (\x. if x IN t then g x else x)`,
  ("@binding:Library/permutations.ml:461:4:RESTRICT_COMPOSE:0", {miz|!s (t :A->bool) f g.
    (t :A->bool) SUBSET s /\
    f permutes s /\
    g permutes s /\
    IMAGE f (t :A->bool) = (t :A->bool) /\
    IMAGE g (t :A->bool) = (t :A->bool)
    ==> (\x. if x IN (t :A->bool) then (f o g) x else x) =
        (\x. if x IN (t :A->bool) then f x else x) o
        (\x. if x IN (t :A->bool) then g x else x) [1]
proof
  !s t f (g :A->A).
      IMAGE (g :A->A) t = t
      ==> IMAGE f t = t
      ==> (g :A->A) permutes s
      ==> f permutes s
      ==> t SUBSET s
      ==> (\x. if x IN t then (f o (g :A->A)) x else x) =
          (\x. if x IN t then f x else x) o
          (\x. if x IN t then (g :A->A) x else x) [2]
  proof
    let s t be A->bool;
    let f g be A->A;
    assume IMAGE g t = t [3];
    assume IMAGE f t = t [4];
    assume g permutes s [5];
    assume f permutes s [6];
    assume t SUBSET s [7];
    !x.
    (if x IN t then f (g x) else x) =
    (if (if x IN t then g x else x) IN t
     then f (if x IN t then g x else x)
     else if x IN t then g x else x) [8]
    proof
      let x be A;
      x IN t
      ==> (if x IN t then f (g x) else x) =
          (if (if x IN t then g x else x) IN t
           then f (if x IN t then g x else x)
           else if x IN t then g x else x) [9]
      proof
        assume x IN t [10];
        g x IN t [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,10;
        g x IN t ==> f (g x) = (if g x IN t then f (g x) else g x) [12]
        proof
          assume g x IN t [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),7,6,5,4,3,10,13;
        f (g x) = (if g x IN t then f (g x) else g x) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(g:A->A) x IN t") ASSUME_TAC),7,6,5,4,3,10,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,10,14;
      ~(x IN t)
      ==> (if x IN t then f (g x) else x) =
          (if (if x IN t then g x else x) IN t
           then f (if x IN t then g x else x)
           else if x IN t then g x else x) [15]
      proof
        assume ~(x IN t) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN t")),7,6,5,4,3,9,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),7,6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Restriction of inverse = inverse of restriction *)
let RESTRICT_INVERSE = Miz3_inline.prove
 (`!s t (f:A->A).
    FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t
    ==> (\x. if x IN t then inverse f x else x) =
        inverse (\x. if x IN t then f x else x)`,
  ("@binding:Library/permutations.ml:476:4:RESTRICT_INVERSE:0", {miz|!s (t :A->bool) f.
    FINITE (t :A->bool) /\
    (t :A->bool) SUBSET s /\
    f permutes s /\
    IMAGE f (t :A->bool) = (t :A->bool)
    ==> (\x. if x IN (t :A->bool) then inverse f x else x) =
        inverse (\x. if x IN (t :A->bool) then f x else x) [1]
proof
  !s t (f :A->A).
      IMAGE (f :A->A) t = t
      ==> (f :A->A) permutes s
      ==> t SUBSET s
      ==> FINITE t
      ==> (\x. if x IN t then inverse (f :A->A) x else x) =
          inverse (\x. if x IN t then (f :A->A) x else x) [2]
  proof
    let s t be A->bool;
    let f be A->A;
    assume IMAGE f t = t [3];
    assume f permutes s [4];
    assume t SUBSET s [5];
    assume FINITE t [6];
    !g.
    (\x. if x IN t then f x else x) = g
    ==> (\x. if x IN t then inverse f x else x) = inverse g [7]
    proof
      let g be A->A;
      assume (\x. if x IN t then f x else x) = g [8];
      ?s. FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8;
      (\x. if x IN t then f x else x) permutes t [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RESTRICT_PERMUTES_SUBSET),6,5,4,3,8,9;
      g permutes t [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),6,5,4,3,8,10;
      g permutes t
      ==> (\x. if x IN t then inverse f x else x) = inverse g [12]
      proof
        assume g permutes t [13];
        !z. z IN t ==> inverse f z IN t [14]
        proof
          let z be A;
          z IN t ==> inverse f z IN t [15]
          proof
            assume z IN t [16];
            z IN IMAGE f t [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,8,13,16;
            !w. w IN t ==> z = f w ==> inverse f z IN t [18]
            proof
              let w be A;
              assume w IN t [19];
              assume z = f w [20];
              (!x y. (inverse f y = x) = f x = y) ==> inverse f z = w [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,16,20,19;
              f permutes s ==> inverse f z = w [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PERMUTES_INVERSE_EQ))),6,5,4,3,8,13,16,20,19,21;
              inverse f z = w [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "(f:A->A) permutes s"))),6,5,4,3,8,13,16,20,19,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inverse (f:A->A) z = w") SUBST1_TAC),6,5,4,3,8,13,16,20,19,23,19;
            (?x. z = f x /\ x IN t) ==> inverse f z IN t [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:A") STRIP_ASSUME_TAC)),6,5,4,3,8,13,16,18;
            z IN IMAGE f t ==> inverse f z IN t [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),6,5,4,3,8,13,16,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(z:A) IN IMAGE (f:A->A) t") MP_TAC),6,5,4,3,8,13,16,17,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,13,15;
        (!z. z IN t ==> inverse f z IN t)
        ==> (\x. if x IN t then inverse f x else x) = inverse g [26]
        proof
          assume !z. z IN t ==> inverse f z IN t [27];
          !y. f (inverse f y) = y [28]
          proof
            let y be A;
            (!x. f (inverse f x) = x) ==> f (inverse f y) = y [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (DISCH_THEN (fun th -> REWRITE_TAC [th])),6,5,4,3,8,13,27;
            f o inverse f = I ==> f (inverse f y) = y [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [FUN_EQ_THM; o_THM; I_THM]))),6,5,4,3,8,13,27,29;
            f o inverse f = I /\ inverse f o f = I
            ==> f (inverse f y) = y [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),6,5,4,3,8,13,27,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (MATCH_MP PERMUTES_INVERSES_o (ASSUME (parse_term "(f:A->A) permutes s")))),6,5,4,3,8,13,27,31;
          (!y. f (inverse f y) = y)
          ==> (\x. if x IN t then inverse f x else x) = inverse g [32]
          proof
            assume !y. f (inverse f y) = y [33];
            !y. (if y IN t then inverse f y else y) = inverse g y [34]
            proof
              let y be A;
              y IN t ==> g (if y IN t then inverse f y else y) = y [35]
              proof
                assume y IN t [36];
                inverse f y IN t [37]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,27,33,36;
                inverse f y IN t ==> g (inverse f y) = y [38]
                proof
                  assume inverse f y IN t [39];
                  f (inverse f y) = f (inverse f y) [40]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REFL_TAC),6,5,4,3,8,13,27,33,36,39,39;
                  ~(inverse f y IN t) ==> inverse f y = f (inverse f y) [41]
                  proof
                    assume ~(inverse f y IN t) [42];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,27,33,36,39,42;
                  (if inverse f y IN t
                   then f (inverse f y)
                   else inverse f y) =
                  f (inverse f y) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,13,27,33,36,39,40,41;
                  g (inverse f y) = f (inverse f y) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),6,5,4,3,8,13,27,33,36,39,43;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(g:A->A) (inverse f y) = f (inverse f y)")
  (fun th -> ASM_REWRITE_TAC [th])),6,5,4,3,8,13,27,33,36,39,44;
                g (inverse f y) = y [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inverse (f:A->A) y IN t") ASSUME_TAC),6,5,4,3,8,13,27,33,36,37,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,13,27,33,36,45;
              ~(y IN t) ==> g (if y IN t then inverse f y else y) = y [46]
              proof
                assume ~(y IN t) [47];
                y IN t ==> f y = y [48]
                proof
                  assume y IN t [49];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,27,33,47,49;
                y = y [50]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REFL_TAC),6,5,4,3,8,13,27,33,47,47;
                (if y IN t then f y else y) = y [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,13,27,33,47,48,50;
                g y = y [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "g"),6,5,4,3,8,13,27,33,47,51;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,13,27,33,47,52;
              g (if y IN t then inverse f y else y) = y [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN t")),6,5,4,3,8,13,27,33,35,46;
              (!x y. (inverse g y = x) = g x = y)
              ==> inverse g y = (if y IN t then inverse f y else y) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),6,5,4,3,8,13,27,33,53;
              inverse g y = (if y IN t then inverse f y else y) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PERMUTES_INVERSE_EQ))),6,5,4,3,8,13,27,33,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_SYM),6,5,4,3,8,13,27,33,55;
            !x. (if x IN t then inverse f x else x) = inverse g x [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),6,5,4,3,8,13,27,33,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,5,4,3,8,13,27,33,56;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!y:A. (f:A->A) (inverse f y) = y") ASSUME_TAC),6,5,4,3,8,13,27,28,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!z:A. z IN t ==> inverse f z IN t") ASSUME_TAC),6,5,4,3,8,13,14,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(g:A->A) permutes t") ASSUME_TAC),6,5,4,3,8,11,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "g = \\x:A. if x IN t then f x else x")),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Helper: restriction of swap(a,b) to a set containing a and b is swap(a,b) *)
let RESTRICT_SWAP = Miz3_inline.prove
 (`!(s:A->bool) a b.
    a IN s /\ b IN s
    ==> (\x. if x IN s then swap(a,b) x else x) = swap(a,b)`,
  ("@binding:Library/permutations.ml:527:4:RESTRICT_SWAP:0", {miz|!s (a :A) b.
    (a :A) IN s /\ b IN s
    ==> (\x. if x IN s then swap ((a :A),b) x else x) = swap ((a :A),b) [1]
proof
  !s a (b :A).
      (b :A) IN s
      ==> a IN s
      ==> (\x. if x IN s then swap (a,(b :A)) x else x) =
          swap (a,(b :A)) [2]
  proof
    let s be A->bool;
    let a b be A;
    assume b IN s [3];
    assume a IN s [4];
    !x. (if x IN s then swap (a,b) x else x) = swap (a,b) x [5]
    proof
      let x be A;
      x IN s ==> (if x IN s then swap (a,b) x else x) = swap (a,b) x [6]
      proof
        assume x IN s [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,7;
      ~(x IN s) ==> (if x IN s then swap (a,b) x else x) = swap (a,b) x [8]
      proof
        assume ~(x IN s) [9];
        x = a ==> x = b [10]
        proof
          assume x = a [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,11;
        x = b ==> ~(x = a) ==> x = a [12]
        proof
          assume x = b [13];
          assume ~(x = a) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,14,13;
        ~(x = b) ==> ~(x = a) ==> x = x [15]
        proof
          assume ~(x = b) [16];
          assume ~(x = a) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,17,16;
        x = (if x = a then b else if x = b then a else x) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT COND_CASES_TAC),4,3,9,10,12,15;
        x = swap (a,b) x [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [swap]),4,3,9,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN s")),4,3,6,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Permutations of index set for iterated operations.                        *)
(* ------------------------------------------------------------------------- *)

let ITERATE_PERMUTE = Miz3_inline.prove
 (`!op. monoidal op
        ==> !f p s. p permutes s ==> iterate op s f = iterate op s (f o p)`,
  ("@binding:Library/permutations.ml:541:4:ITERATE_PERMUTE:0", {miz|!(op:?167057->?167057->?167057). (monoidal op
==> (forall f (p :?167056->?167056) s.
         (p :?167056->?167056) permutes s
         ==> iterate op s f = iterate op s (f o (p :?167056->?167056))))
proof
  let op be ?167057->?167057->?167057;
  assume monoidal op [hyp];
  let f be ?167056->?167057;
  let p be ?167056->?167056;
  let s be ?167056->bool;
  assume p permutes s [hyp2];
  (forall x. x IN s ==> p x IN s) /\
  (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [sufficient] by ASM_MESON_TAC [permutes], hyp2;
qed by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP ITERATE_BIJECTION)), hyp, hyp2, sufficient;
|miz}));;

let NSUM_PERMUTE = Miz3_inline.prove
 (`!f p s. p permutes s ==> nsum s f = nsum s (f o p)`,
  ("@binding:Library/permutations.ml:548:4:NSUM_PERMUTE:0", {miz|!(f:?167088->num) p s. (p permutes s ==> nsum s f = nsum s (f o p))
proof
  monoidal (+) [sufficient2] by REWRITE_TAC [MONOIDAL_ADD];
  forall f (p :?167088->?167088) s.
      (p :?167088->?167088) permutes s
      ==> iterate (+) s f = iterate (+) s (f o (p :?167088->?167088)) [sufficient] by MATCH_MP_TAC ITERATE_PERMUTE, sufficient2;
qed by REWRITE_TAC [nsum], sufficient;
|miz}));;

let NSUM_PERMUTE_NUMSEG = Miz3_inline.prove
 (`!f p m n. p permutes m..n ==> nsum(m..n) f = nsum(m..n) (f o p)`,
  ("@binding:Library/permutations.ml:553:4:NSUM_PERMUTE_NUMSEG:0", {miz|forall f p m n. p permutes m..n ==> nsum (m..n) f = nsum (m..n) (f o p) by MESON_TAC [NSUM_PERMUTE; FINITE_NUMSEG];
|miz}));;

let SUM_PERMUTE = Miz3_inline.prove
 (`!f p s. p permutes s ==> sum s f = sum s (f o p)`,
  ("@binding:Library/permutations.ml:557:4:SUM_PERMUTE:0", {miz|!(f:?167162->real) p s. (p permutes s ==> sum s f = sum s (f o p))
proof
  (monoidal :(real->real->real)->bool) (+) [sufficient2] by REWRITE_TAC [MONOIDAL_REAL_ADD];
  (!(f :?167162->real).
   forall p s. p permutes s ==> iterate (+) s f = iterate (+) s (f o p)) [sufficient] by MATCH_MP_TAC ITERATE_PERMUTE, sufficient2;
qed by REWRITE_TAC [sum], sufficient;
|miz}));;

let SUM_PERMUTE_NUMSEG = Miz3_inline.prove
 (`!f p m n. p permutes m..n ==> sum(m..n) f = sum(m..n) (f o p)`,
  ("@binding:Library/permutations.ml:562:4:SUM_PERMUTE_NUMSEG:0", {miz|forall f p m n. p permutes m..n ==> sum (m..n) f = sum (m..n) (f o p) by MESON_TAC [SUM_PERMUTE; FINITE_NUMSEG];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various combinations of transpositions with 2, 1 and 0 common elements.   *)
(* ------------------------------------------------------------------------- *)

let SWAP_COMMON = Miz3_inline.prove
 (`!a b c:A. ~(a = c) /\ ~(b = c)
             ==> swap(a,b) o swap(a,c) = swap(b,c) o swap(a,b)`,
  ("@binding:Library/permutations.ml:570:4:SWAP_COMMON:0", {miz|(!(a :A).
 !b c.
     ~(a = c) /\ ~(b = c)
     ==> swap (a,b) o swap (a,c) = swap (b,c) o swap (a,b)) [1]
proof
  !c (a :A) b.
      ~((a :A) = c) /\ ~(b = c)
      ==> swap ((a :A),b) o swap ((a :A),c) =
          swap (b,c) o swap ((a :A),b) [2]
  proof
    let c a b be A;
    ~(a = c) /\ ~(b = c)
    ==> (!x.
    (if (if x = a then c else if x = c then a else x) = a
     then b
     else if (if x = a then c else if x = c then a else x) = b
         then a
         else if x = a then c else if x = c then a else x) =
    (if (if x = a then b else if x = b then a else x) = b
     then c
     else if (if x = a then b else if x = b then a else x) = c
         then b
         else if x = a then b else if x = b then a else x)) [3]
    proof
      assume ~(a = c) /\ ~(b = c) [4];
      !x.
          (if (if x = a then c else if x = c then a else x) = a
           then b
           else if (if x = a then c else if x = c then a else x) = b
                then a
                else if x = a then c else if x = c then a else x) =
          (if (if x = a then b else if x = b then a else x) = b
           then c
           else if (if x = a then b else if x = b then a else x) = c
                then b
                else if x = a then b else if x = b then a else x) [5]
      proof
        let x be A;
        x = c
        ==> x = b
        ==> x = a
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [6]
        proof
          assume x = c [7];
          assume x = b [8];
          assume x = a [9];
          ~(a = a) /\ ~(a = a)
          ==> (if (if a = a then a else if a = a then a else a) = a
               then a
               else if (if a = a then a else if a = a then a else a) =
                       a
                    then a
                    else if a = a then a else if a = a then a else a) =
              (if (if a = a then a else if a = a then a else a) = a
               then a
               else if (if a = a then a else if a = a then a else a) =
                       a
                    then a
                    else if a = a then a else if a = a then a else a) [10]
          proof
            assume ~(a = a) /\ ~(a = a) [11];
          qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,9,8,7,10;
        ~(x = c)
        ==> x = b
        ==> x = a
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [12]
        proof
          assume ~(x = c) [13];
          assume x = b [14];
          assume x = a [15];
          ~(a = c)
          ==> ~(a = c) /\ ~(a = c)
          ==> (if (if a = a then c else if a = c then a else a) = a
               then a
               else if (if a = a then c else if a = c then a else a) =
                       a
                    then a
                    else if a = a then c else if a = c then a else a) =
              (if (if a = a then a else if a = a then a else a) = a
               then c
               else if (if a = a then a else if a = a then a else a) =
                       c
                    then a
                    else if a = a then a else if a = a then a else a) [16]
          proof
            assume ~(a = c) [17];
            assume ~(a = c) /\ ~(a = c) [18];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),18,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,15,14,13,16;
        x = c
        ==> ~(x = b)
        ==> x = a
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [19]
        proof
          assume x = c [20];
          assume ~(x = b) [21];
          assume x = a [22];
          ~(a = b)
          ==> ~(a = a) /\ ~(b = a)
          ==> (if (if a = a then a else if a = a then a else a) = a
               then b
               else if (if a = a then a else if a = a then a else a) =
                       b
                    then a
                    else if a = a then a else if a = a then a else a) =
              (if (if a = a then b else if a = b then a else a) = b
               then a
               else if (if a = a then b else if a = b then a else a) =
                       a
                    then b
                    else if a = a then b else if a = b then a else a) [23]
          proof
            assume ~(a = b) [24];
            assume ~(a = a) /\ ~(b = a) [25];
            F [26] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),25,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),25,24,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,22,21,20,23;
        ~(x = c)
        ==> ~(x = b)
        ==> x = a
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [27]
        proof
          assume ~(x = c) [28];
          assume ~(x = b) [29];
          assume x = a [30];
          ~(a = c)
          ==> ~(a = b)
          ==> (if (if a = a then c else if a = c then a else a) = a
               then b
               else if (if a = a then c else if a = c then a else a) =
                       b
                    then a
                    else if a = a then c else if a = c then a else a) =
              (if (if a = a then b else if a = b then a else a) = b
               then c
               else if (if a = a then b else if a = b then a else a) =
                       c
                    then b
                    else if a = a then b else if a = b then a else a) [31]
          proof
            assume ~(a = c) [32];
            assume ~(a = b) [33];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,33,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,30,29,28,31;
        x = c
        ==> x = b
        ==> ~(x = a)
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [34]
        proof
          assume x = c [35];
          assume x = b [36];
          assume ~(x = a) [37];
          ~(b = a)
          ==> ~(a = b) /\ ~(b = b)
          ==> (if (if b = a then b else if b = b then a else b) = a
               then b
               else if (if b = a then b else if b = b then a else b) =
                       b
                    then a
                    else if b = a then b else if b = b then a else b) =
              (if (if b = a then b else if b = b then a else b) = b
               then b
               else if (if b = a then b else if b = b then a else b) =
                       b
                    then b
                    else if b = a then b else if b = b then a else b) [38]
          proof
            assume ~(b = a) [39];
            assume ~(a = b) /\ ~(b = b) [40];
            F [41] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),40,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),40,39,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,37,36,35,38;
        ~(x = c)
        ==> x = b
        ==> ~(x = a)
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [42]
        proof
          assume ~(x = c) [43];
          assume x = b [44];
          assume ~(x = a) [45];
          ~(b = c)
          ==> ~(b = a)
          ==> (if (if b = a then c else if b = c then a else b) = a
               then b
               else if (if b = a then c else if b = c then a else b) =
                       b
                    then a
                    else if b = a then c else if b = c then a else b) =
              (if (if b = a then b else if b = b then a else b) = b
               then c
               else if (if b = a then b else if b = b then a else b) =
                       c
                    then b
                    else if b = a then b else if b = b then a else b) [46]
          proof
            assume ~(b = c) [47];
            assume ~(b = a) [48];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,48,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,45,44,43,46;
        x = c
        ==> ~(x = b)
        ==> ~(x = a)
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [49]
        proof
          assume x = c [50];
          assume ~(x = b) [51];
          assume ~(x = a) [52];
          ~(c = b)
          ==> ~(c = a)
          ==> (if (if c = a then c else if c = c then a else c) = a
               then b
               else if (if c = a then c else if c = c then a else c) =
                       b
                    then a
                    else if c = a then c else if c = c then a else c) =
              (if (if c = a then b else if c = b then a else c) = b
               then c
               else if (if c = a then b else if c = b then a else c) =
                       c
                    then b
                    else if c = a then b else if c = b then a else c) [53]
          proof
            assume ~(c = b) [54];
            assume ~(c = a) [55];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,55,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,52,51,50,53;
        ~(x = c)
        ==> ~(x = b)
        ==> ~(x = a)
        ==> (if (if x = a then c else if x = c then a else x) = a
             then b
             else if (if x = a then c else if x = c then a else x) = b
                  then a
                  else if x = a then c else if x = c then a else x) =
            (if (if x = a then b else if x = b then a else x) = b
             then c
             else if (if x = a then b else if x = b then a else x) = c
                  then b
                  else if x = a then b else if x = b then a else x) [56]
        proof
          assume ~(x = c) [57];
          assume ~(x = b) [58];
          assume ~(x = a) [59];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,59,58,57;
      qed
        by MIZ3_HOL_BRANCHES [""] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "x:A = a"; parse_term "x:A = b"; parse_term "x:A = c"]),4,6,12,19,27,34,42,49,56;
    qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "x:A")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; swap; o_THM; I_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SWAP_COMMON' = Miz3_inline.prove
 (`!a b c:A. ~(a = b) /\ ~(a = c)
             ==> swap(a,c) o swap(b,c) = swap(b,c) o swap(a,b)`,
  ("@binding:Library/permutations.ml:579:4:SWAP_COMMON':0", {miz|!(a:A) b c. (~(a = b) /\ ~(a = c)
==> swap (a,c) o swap (b,c) = swap (b,c) o swap (a,b))
proof
  let a b c be A;
  assume ~(a = b) /\ ~(a = c) [hyp];
  swap (c,a) o swap (b,c) = swap (b,c) o swap (a,b) [sufficient] by (ASM_SIMP_TAC [GSYM SWAP_COMMON] THEN REWRITE_TAC [SWAP_SYM]), hyp;
qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [SWAP_SYM], hyp, sufficient;
|miz}));;

let SWAP_INDEPENDENT = Miz3_inline.prove
 (`!a b c d:A. ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d)
               ==> swap(a,b) o swap(c,d) = swap(c,d) o swap(a,b)`,
  ("@binding:Library/permutations.ml:586:4:SWAP_INDEPENDENT:0", {miz|(!(a :A).
 !b c d.
     ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d)
     ==> swap (a,b) o swap (c,d) = swap (c,d) o swap (a,b)) [1]
proof
  !c d (a :A) b.
      ~((a :A) = c) /\ ~((a :A) = d) /\ ~(b = c) /\ ~(b = d)
      ==> swap ((a :A),b) o swap (c,d) = swap (c,d) o swap ((a :A),b) [2]
  proof
    let c d a b be A;
    ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d)
    ==> (!x.
    (if (if x = c then d else if x = d then c else x) = a
     then b
     else if (if x = c then d else if x = d then c else x) = b
         then a
         else if x = c then d else if x = d then c else x) =
    (if (if x = a then b else if x = b then a else x) = c
     then d
     else if (if x = a then b else if x = b then a else x) = d
         then c
         else if x = a then b else if x = b then a else x)) [3]
    proof
      assume ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) [4];
      !x.
          (if (if x = c then d else if x = d then c else x) = a
           then b
           else if (if x = c then d else if x = d then c else x) = b
                then a
                else if x = c then d else if x = d then c else x) =
          (if (if x = a then b else if x = b then a else x) = c
           then d
           else if (if x = a then b else if x = b then a else x) = d
                then c
                else if x = a then b else if x = b then a else x) [5]
      proof
        let x be A;
        x = c
        ==> x = b
        ==> x = a
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [6]
        proof
          assume x = c [7];
          assume x = b [8];
          assume x = a [9];
          ~(a = a) /\ ~(a = d) /\ ~(a = a) /\ ~(a = d)
          ==> (if (if a = a then d else if a = d then a else a) = a
               then a
               else if (if a = a then d else if a = d then a else a) =
                       a
                    then a
                    else if a = a then d else if a = d then a else a) =
              (if (if a = a then a else if a = a then a else a) = a
               then d
               else if (if a = a then a else if a = a then a else a) =
                       d
                    then a
                    else if a = a then a else if a = a then a else a) [10]
          proof
            assume ~(a = a) /\ ~(a = d) /\ ~(a = a) /\ ~(a = d) [11];
            F [12] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),11;
          qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,9,8,7,10;
        ~(x = c)
        ==> x = b
        ==> x = a
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [13]
        proof
          assume ~(x = c) [14];
          assume x = b [15];
          assume x = a [16];
          ~(a = c)
          ==> ~(a = c) /\ ~(a = d) /\ ~(a = c) /\ ~(a = d)
          ==> (if (if a = c then d else if a = d then c else a) = a
               then a
               else if (if a = c then d else if a = d then c else a) =
                       a
                    then a
                    else if a = c then d else if a = d then c else a) =
              (if (if a = a then a else if a = a then a else a) = c
               then d
               else if (if a = a then a else if a = a then a else a) =
                       d
                    then c
                    else if a = a then a else if a = a then a else a) [17]
          proof
            assume ~(a = c) [18];
            assume ~(a = c) /\ ~(a = d) /\ ~(a = c) /\ ~(a = d) [19];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),19,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,16,15,14,17;
        x = c
        ==> ~(x = b)
        ==> x = a
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [20]
        proof
          assume x = c [21];
          assume ~(x = b) [22];
          assume x = a [23];
          ~(a = b)
          ==> ~(a = a) /\ ~(a = d) /\ ~(b = a) /\ ~(b = d)
          ==> (if (if a = a then d else if a = d then a else a) = a
               then b
               else if (if a = a then d else if a = d then a else a) =
                       b
                    then a
                    else if a = a then d else if a = d then a else a) =
              (if (if a = a then b else if a = b then a else a) = a
               then d
               else if (if a = a then b else if a = b then a else a) =
                       d
                    then a
                    else if a = a then b else if a = b then a else a) [24]
          proof
            assume ~(a = b) [25];
            assume ~(a = a) /\ ~(a = d) /\ ~(b = a) /\ ~(b = d) [26];
            F [27] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),26,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),26,25,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,23,22,21,24;
        ~(x = c)
        ==> ~(x = b)
        ==> x = a
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [28]
        proof
          assume ~(x = c) [29];
          assume ~(x = b) [30];
          assume x = a [31];
          ~(a = c)
          ==> ~(a = b)
          ==> (if (if a = c then d else if a = d then c else a) = a
               then b
               else if (if a = c then d else if a = d then c else a) =
                       b
                    then a
                    else if a = c then d else if a = d then c else a) =
              (if (if a = a then b else if a = b then a else a) = c
               then d
               else if (if a = a then b else if a = b then a else a) =
                       d
                    then c
                    else if a = a then b else if a = b then a else a) [32]
          proof
            assume ~(a = c) [33];
            assume ~(a = b) [34];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,34,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,31,30,29,32;
        x = c
        ==> x = b
        ==> ~(x = a)
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [35]
        proof
          assume x = c [36];
          assume x = b [37];
          assume ~(x = a) [38];
          ~(b = a)
          ==> ~(a = b) /\ ~(a = d) /\ ~(b = b) /\ ~(b = d)
          ==> (if (if b = b then d else if b = d then b else b) = a
               then b
               else if (if b = b then d else if b = d then b else b) =
                       b
                    then a
                    else if b = b then d else if b = d then b else b) =
              (if (if b = a then b else if b = b then a else b) = b
               then d
               else if (if b = a then b else if b = b then a else b) =
                       d
                    then b
                    else if b = a then b else if b = b then a else b) [39]
          proof
            assume ~(b = a) [40];
            assume ~(a = b) /\ ~(a = d) /\ ~(b = b) /\ ~(b = d) [41];
            F [42] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),41,40;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),41,40,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,38,37,36,39;
        ~(x = c)
        ==> x = b
        ==> ~(x = a)
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [43]
        proof
          assume ~(x = c) [44];
          assume x = b [45];
          assume ~(x = a) [46];
          ~(b = c)
          ==> ~(b = a)
          ==> (if (if b = c then d else if b = d then c else b) = a
               then b
               else if (if b = c then d else if b = d then c else b) =
                       b
                    then a
                    else if b = c then d else if b = d then c else b) =
              (if (if b = a then b else if b = b then a else b) = c
               then d
               else if (if b = a then b else if b = b then a else b) =
                       d
                    then c
                    else if b = a then b else if b = b then a else b) [47]
          proof
            assume ~(b = c) [48];
            assume ~(b = a) [49];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,49,48;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,46,45,44,47;
        x = c
        ==> ~(x = b)
        ==> ~(x = a)
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [50]
        proof
          assume x = c [51];
          assume ~(x = b) [52];
          assume ~(x = a) [53];
          ~(c = b)
          ==> ~(c = a)
          ==> (if (if c = c then d else if c = d then c else c) = a
               then b
               else if (if c = c then d else if c = d then c else c) =
                       b
                    then a
                    else if c = c then d else if c = d then c else c) =
              (if (if c = a then b else if c = b then a else c) = c
               then d
               else if (if c = a then b else if c = b then a else c) =
                       d
                    then c
                    else if c = a then b else if c = b then a else c) [54]
          proof
            assume ~(c = b) [55];
            assume ~(c = a) [56];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,56,55;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),4,53,52,51,54;
        ~(x = c)
        ==> ~(x = b)
        ==> ~(x = a)
        ==> (if (if x = c then d else if x = d then c else x) = a
             then b
             else if (if x = c then d else if x = d then c else x) = b
                  then a
                  else if x = c then d else if x = d then c else x) =
            (if (if x = a then b else if x = b then a else x) = c
             then d
             else if (if x = a then b else if x = b then a else x) = d
                  then c
                  else if x = a then b else if x = b then a else x) [57]
        proof
          assume ~(x = c) [58];
          assume ~(x = b) [59];
          assume ~(x = a) [60];
          (if (if x = d then c else x) = a
           then b
           else if (if x = d then c else x) = b
                then a
                else if x = d then c else x) =
          (if x = d then c else x) [61]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,60,59,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,60,59,58,61;
      qed
        by MIZ3_HOL_BRANCHES [""] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "x:A = a"; parse_term "x:A = b"; parse_term "x:A = c"]),4,6,13,20,28,35,43,50,57;
    qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "x:A")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; swap; o_THM; I_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Three-cycles: pure permutation combinatorics                              *)
(* ------------------------------------------------------------------------- *)

(* A 3-cycle (a b c) sends a -> b -> c -> a, fixes everything else *)
let three_cycle = new_definition
 `three_cycle (a:A) b c =
    \x:A. if x = a then b else if x = b then c else if x = c then a else x`;;

let PERMUTES_THREE_CYCLE = Miz3_inline.prove
 (`!s a b c:A. a IN s /\ b IN s /\ c IN s /\
               ~(a = b) /\ ~(b = c) /\ ~(a = c)
               ==> three_cycle a b c permutes s`,
  ("@binding:Library/permutations.ml:604:4:PERMUTES_THREE_CYCLE:0", {miz|!(s:A->bool) a b c. (a IN s /\ b IN s /\ c IN s /\ ~(a = b) /\ ~(b = c) /\ ~(a = c)
==> three_cycle a b c permutes s)
proof
  let s be A->bool;
  let a b c be A;
  assume a IN s /\ b IN s /\ c IN s /\ ~(a = b) /\ ~(b = c) /\ ~(a = c) [hyp];
qed by (REWRITE_TAC [permutes; three_cycle] THEN ASM_MESON_TAC []), hyp;
|miz}));;

(* Composition of a three-cycle with its reverse gives identity *)
let THREE_CYCLE_COMPOSE_REVERSE = Miz3_inline.prove
 (`!a b c:A. ~(a = b) /\ ~(b = c) /\ ~(a = c)
    ==> three_cycle a b c o three_cycle a c b = I /\
        three_cycle a c b o three_cycle a b c = I`,
  ("@binding:Library/permutations.ml:612:4:THREE_CYCLE_COMPOSE_REVERSE:0", {miz|!(a:A) b c. (~(a = b) /\ ~(b = c) /\ ~(a = c)
==> three_cycle a b c o three_cycle a c b = I /\
    three_cycle a c b o three_cycle a b c = I) by (REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM; three_cycle] THEN MESON_TAC []);
|miz}));;

let THREE_CYCLE_INVERSE = Miz3_inline.prove
 (`!a b c:A. ~(a = b) /\ ~(b = c) /\ ~(a = c)
    ==> inverse (three_cycle a b c) = three_cycle a c b`,
  ("@binding:Library/permutations.ml:618:4:THREE_CYCLE_INVERSE:0", {miz|!(a:A) b c. (~(a = b) /\ ~(b = c) /\ ~(a = c)
==> inverse (three_cycle a b c) = three_cycle a c b)
proof
  let a b c be A;
  assume ~(a = b) /\ ~(b = c) /\ ~(a = c) [hyp];
  (~(a = b) /\ ~(b = c) /\ ~(a = c)
   ==> three_cycle a b c o three_cycle a c b = I /\
       three_cycle a c b o three_cycle a b c = I)
  ==> (forall x. three_cycle a b c (three_cycle a c b x) = x) /\
      (forall x. three_cycle a c b (three_cycle a b c x) = x) [sufficient2] by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [FUN_EQ_THM; o_THM; I_THM]), hyp;
  (forall x. three_cycle a b c (three_cycle a c b x) = x) /\
  (forall x. three_cycle a c b (three_cycle a b c x) = x) [sufficient] by MP_TAC
    (SPECL [`a:A`; `b:A`; `c:A`]
       THREE_CYCLE_COMPOSE_REVERSE), hyp, sufficient2;
qed by MATCH_MP_TAC INVERSE_UNIQUE_ALT, sufficient;
|miz}));;

(* Key commutator identity: (x_a x_b x_c) = sigma^{-1} tau^{-1} sigma tau  *)
(* where sigma = (x_d x_a x_c) and tau = (x_c x_e x_b):                    *)
(* every 3-cycle is a commutator of two 3-cycles (when n >= 5).            *)
(* This is the core combinatorial fact for proving S_n is not solvable.    *)

let THREE_CYCLE_AS_COMMUTATOR = Miz3_inline.prove
 (`!a b c d e:A.
     ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(a = e) /\
     ~(b = c) /\ ~(b = d) /\ ~(b = e) /\
     ~(c = d) /\ ~(c = e) /\
     ~(d = e)
     ==> three_cycle a b c =
         (three_cycle d c a) o
         (three_cycle c b e) o
         (three_cycle d a c) o
         (three_cycle c e b)`,
  ("@binding:Library/permutations.ml:631:4:THREE_CYCLE_AS_COMMUTATOR:0", {miz|(!(a :A).
 !b c d e.
     ~(a = b) /\
     ~(a = c) /\
     ~(a = d) /\
     ~(a = e) /\
     ~(b = c) /\
     ~(b = d) /\
     ~(b = e) /\
     ~(c = d) /\
     ~(c = e) /\
     ~(d = e)
     ==> three_cycle a b c =
         three_cycle d c a o
         three_cycle c b e o
         three_cycle d a c o
         three_cycle c e b) [1]
proof
  (!(d :A).
   !a c e b.
       ~(d = e)
       ==> ~(c = e)
       ==> ~(c = d)
       ==> ~(b = e)
       ==> ~(b = d)
       ==> ~(b = c)
       ==> ~(a = e)
       ==> ~(a = d)
       ==> ~(a = c)
       ==> ~(a = b)
       ==> three_cycle a b c =
           three_cycle d c a o
           three_cycle c b e o
           three_cycle d a c o
           three_cycle c e b) [2]
  proof
    let d a c e b be A;
    assume ~(d = e) [3];
    assume ~(c = e) [4];
    assume ~(c = d) [5];
    assume ~(b = e) [6];
    assume ~(b = d) [7];
    assume ~(b = c) [8];
    assume ~(a = e) [9];
    assume ~(a = d) [10];
    assume ~(a = c) [11];
    assume ~(a = b) [12];
    !x.
    (if x = a then b else if x = b then c else if x = c then a else x) =
    (if (if (if (if x = c
           then e
           else if x = e then b else if x = b then c else x) =
          d then a
       else if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               a then c
       else if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               c then d
       else if x = c then e
       else if x = e then b
       else if x = b then c
       else x) =
      c then b
     else if (if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               d then a
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    a then c
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    c then d
            else if x = c then e
            else if x = e then b
            else if x = b then c
            else x) =
           b then e
     else if (if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               d then a
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    a then c
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    c then d
            else if x = c then e
            else if x = e then b
            else if x = b then c
            else x) =
           e then c
     else if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           d then a
     else if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           a then c
     else if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           c then d
     else if x = c then e
     else if x = e then b
     else if x = b then c
     else x) =
    d then c
     else if (if (if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               d then a
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    a then c
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    c then d
            else if x = c then e
            else if x = e then b
            else if x = b then c
            else x) =
           c then b
        else if (if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                b then e
        else if (if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                e then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                d then a
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                a then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                c then d
        else if x = c then e
        else if x = e then b
        else if x = b then c
        else x) =
       c then a
     else if (if (if (if x = c
                then e
                else if x = e then b else if x = b then c else x) =
               d then a
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    a then c
            else if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    c then d
            else if x = c then e
            else if x = e then b
            else if x = b then c
            else x) =
           c then b
        else if (if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                b then e
        else if (if (if x = c
                     then e
                     else if x = e then b else if x = b then c else x) =
                    d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                e then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                d then a
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                a then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                c then d
        else if x = c then e
        else if x = e then b
        else if x = b then c
        else x) =
       a then d
     else if (if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           d then a
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                a then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                c then d
        else if x = c then e
        else if x = e then b
        else if x = b then c
        else x) =
       c then b
     else if (if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           d then a
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                a then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                c then d
        else if x = c then e
        else if x = e then b
        else if x = b then c
        else x) =
       b then e
     else if (if (if x = c
            then e
            else if x = e then b else if x = b then c else x) =
           d then a
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                a then c
        else if (if x = c
                 then e
                 else if x = e then b else if x = b then c else x) =
                c then d
        else if x = c then e
        else if x = e then b
        else if x = b then c
        else x) =
       e then c
     else if (if x = c
        then e
        else if x = e then b else if x = b then c else x) =
       d then a
     else if (if x = c
        then e
        else if x = e then b else if x = b then c else x) =
       a then c
     else if (if x = c
        then e
        else if x = e then b else if x = b then c else x) =
       c then d
     else if x = c then e
     else if x = e then b
     else if x = b then c
     else x) [13]
    proof
      let x be A;
      x = a
      ==> (if x = a
           then b
           else if x = b then c else if x = c then a else x) =
          (if (if (if (if x = c
                       then e
                       else if x = e then b else if x = b then c else x) =
                      d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) =
                  c then b
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       b then e
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       e then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       a then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       c then d
               else if x = c then e
               else if x = e then b
               else if x = b then c
               else x) =
              d then c
           else if (if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            b then e
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            e then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   c then a
           else if (if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            b then e
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            e then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   a then d
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   c then b
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   b then e
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   e then c
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   d then a
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   a then c
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   c then d
           else if x = c then e
           else if x = e then b
           else if x = b then c
           else x) [14]
      proof
        assume x = a [15];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,15;
      ~(x = a)
      ==> (if x = a
           then b
           else if x = b then c else if x = c then a else x) =
          (if (if (if (if x = c
                       then e
                       else if x = e then b else if x = b then c else x) =
                      d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) =
                  c then b
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       b then e
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       e then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       a then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       c then d
               else if x = c then e
               else if x = e then b
               else if x = b then c
               else x) =
              d then c
           else if (if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            b then e
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            e then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   c then a
           else if (if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            b then e
                    else if (if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     a then c
                             else if (if x = c
                                      then e
                                      else if x = e
                                           then b
                                           else if x = b then c else x) =
                                     c then d
                             else if x = c then e
                             else if x = e then b
                             else if x = b then c
                             else x) =
                            e then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   a then d
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   c then b
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   b then e
           else if (if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            a then c
                    else if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            c then d
                    else if x = c then e
                    else if x = e then b
                    else if x = b then c
                    else x) =
                   e then c
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   d then a
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   a then c
           else if (if x = c
                    then e
                    else if x = e then b else if x = b then c else x) =
                   c then d
           else if x = c then e
           else if x = e then b
           else if x = b then c
           else x) [16]
      proof
        assume ~(x = a) [17];
        x = b
        ==> (if x = a
             then b
             else if x = b then c else if x = c then a else x) =
            (if (if (if (if x = c
                         then e
                         else if x = e
                              then b
                              else if x = b then c else x) =
                        d then a
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             a then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             c then d
                     else if x = c then e
                     else if x = e then b
                     else if x = b then c
                     else x) =
                    c then b
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         b then e
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         e then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                d then c
             else if (if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              b then e
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              e then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     c then a
             else if (if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              b then e
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              e then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     a then d
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     c then b
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     b then e
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     e then c
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     d then a
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     a then c
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     c then d
             else if x = c then e
             else if x = e then b
             else if x = b then c
             else x) [18]
        proof
          assume x = b [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,17,19;
        ~(x = b)
        ==> (if x = a
             then b
             else if x = b then c else if x = c then a else x) =
            (if (if (if (if x = c
                         then e
                         else if x = e
                              then b
                              else if x = b then c else x) =
                        d then a
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             a then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             c then d
                     else if x = c then e
                     else if x = e then b
                     else if x = b then c
                     else x) =
                    c then b
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         b then e
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         e then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) =
                d then c
             else if (if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              b then e
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              e then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     c then a
             else if (if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              b then e
                      else if (if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       a then c
                               else if (if x = c
                                        then e
                                        else if x = e
                                             then b
                                             else if x = b
                                                  then c
                                                  else x) =
                                       c then d
                               else if x = c then e
                               else if x = e then b
                               else if x = b then c
                               else x) =
                              e then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     a then d
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     c then b
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     b then e
             else if (if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              a then c
                      else if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              c then d
                      else if x = c then e
                      else if x = e then b
                      else if x = b then c
                      else x) =
                     e then c
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     d then a
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     a then c
             else if (if x = c
                      then e
                      else if x = e then b else if x = b then c else x) =
                     c then d
             else if x = c then e
             else if x = e then b
             else if x = b then c
             else x) [20]
        proof
          assume ~(x = b) [21];
          x = c
          ==> (if x = a
               then b
               else if x = b then c else if x = c then a else x) =
              (if (if (if (if x = c
                           then e
                           else if x = e
                                then b
                                else if x = b then c else x) =
                          d then a
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               a then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               c then d
                       else if x = c then e
                       else if x = e then b
                       else if x = b then c
                       else x) =
                      c then b
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           b then e
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           e then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) =
                  d then c
               else if (if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                b then e
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                e then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then a
               else if (if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                b then e
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                e then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       a then d
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       b then e
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       e then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       a then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       c then d
               else if x = c then e
               else if x = e then b
               else if x = b then c
               else x) [22]
          proof
            assume x = c [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,17,21,23;
          ~(x = c)
          ==> (if x = a
               then b
               else if x = b then c else if x = c then a else x) =
              (if (if (if (if x = c
                           then e
                           else if x = e
                                then b
                                else if x = b then c else x) =
                          d then a
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               a then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               c then d
                       else if x = c then e
                       else if x = e then b
                       else if x = b then c
                       else x) =
                      c then b
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           b then e
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           e then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) =
                  d then c
               else if (if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                b then e
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                e then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then a
               else if (if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                b then e
                        else if (if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         a then c
                                 else if (if x = c
                                          then e
                                          else if x = e
                                               then b
                                               else if x = b
                                                    then c
                                                    else x) =
                                         c then d
                                 else if x = c then e
                                 else if x = e then b
                                 else if x = b then c
                                 else x) =
                                e then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       a then d
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       c then b
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       b then e
               else if (if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                a then c
                        else if (if x = c
                                 then e
                                 else if x = e
                                      then b
                                      else if x = b then c else x) =
                                c then d
                        else if x = c then e
                        else if x = e then b
                        else if x = b then c
                        else x) =
                       e then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       d then a
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       a then c
               else if (if x = c
                        then e
                        else if x = e
                             then b
                             else if x = b then c else x) =
                       c then d
               else if x = c then e
               else if x = e then b
               else if x = b then c
               else x) [24]
          proof
            assume ~(x = c) [25];
            x = d
            ==> (if x = a
                 then b
                 else if x = b then c else if x = c then a else x) =
                (if (if (if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                         else if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 a then c
                         else if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 c then d
                         else if x = c then e
                         else if x = e then b
                         else if x = b then c
                         else x) =
                        c then b
                     else if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             b then e
                     else if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             e then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             a then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             c then d
                     else if x = c then e
                     else if x = e then b
                     else if x = b then c
                     else x) =
                    d then c
                 else if (if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             c then b
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  b then e
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  e then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then a
                 else if (if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             c then b
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  b then e
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  e then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         a then d
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         b then e
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         e then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) [26]
            proof
              assume x = d [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,17,21,25,27;
            ~(x = d)
            ==> (if x = a
                 then b
                 else if x = b then c else if x = c then a else x) =
                (if (if (if (if x = c
                             then e
                             else if x = e
                                  then b
                                  else if x = b then c else x) =
                            d then a
                         else if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 a then c
                         else if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 c then d
                         else if x = c then e
                         else if x = e then b
                         else if x = b then c
                         else x) =
                        c then b
                     else if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             b then e
                     else if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             e then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             a then c
                     else if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             c then d
                     else if x = c then e
                     else if x = e then b
                     else if x = b then c
                     else x) =
                    d then c
                 else if (if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             c then b
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  b then e
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  e then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then a
                 else if (if (if (if x = c
                                  then e
                                  else if x = e
                                       then b
                                       else if x = b then c else x) =
                                 d then a
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      a then c
                              else if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      c then d
                              else if x = c then e
                              else if x = e then b
                              else if x = b then c
                              else x) =
                             c then b
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  b then e
                          else if (if (if x = c
                                       then e
                                       else if x = e
                                            then b
                                            else if x = b then c else x) =
                                      d then a
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           a then c
                                   else if (if x = c
                                            then e
                                            else if x = e
                                                 then b
                                                 else if x = b
                                                      then c
                                                      else x) =
                                           c then d
                                   else if x = c then e
                                   else if x = e then b
                                   else if x = b then c
                                   else x) =
                                  e then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         a then d
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         c then b
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         b then e
                 else if (if (if x = c
                              then e
                              else if x = e
                                   then b
                                   else if x = b then c else x) =
                             d then a
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  a then c
                          else if (if x = c
                                   then e
                                   else if x = e
                                        then b
                                        else if x = b then c else x) =
                                  c then d
                          else if x = c then e
                          else if x = e then b
                          else if x = b then c
                          else x) =
                         e then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         d then a
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         a then c
                 else if (if x = c
                          then e
                          else if x = e
                               then b
                               else if x = b then c else x) =
                         c then d
                 else if x = c then e
                 else if x = e then b
                 else if x = b then c
                 else x) [28]
            proof
              assume ~(x = d) [29];
              x = e
              ==> (if x = a
                   then b
                   else if x = b then c else if x = c then a else x) =
                  (if (if (if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                           else if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   a then c
                           else if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   c then d
                           else if x = c then e
                           else if x = e then b
                           else if x = b then c
                           else x) =
                          c then b
                       else if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               b then e
                       else if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               e then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               a then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               c then d
                       else if x = c then e
                       else if x = e then b
                       else if x = b then c
                       else x) =
                      d then c
                   else if (if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               c then b
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    b then e
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    e then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then a
                   else if (if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               c then b
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    b then e
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    e then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           a then d
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           b then e
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           e then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) [30]
              proof
                assume x = e [31];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,17,21,25,29,31;
              ~(x = e)
              ==> (if x = a
                   then b
                   else if x = b then c else if x = c then a else x) =
                  (if (if (if (if x = c
                               then e
                               else if x = e
                                    then b
                                    else if x = b then c else x) =
                              d then a
                           else if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   a then c
                           else if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   c then d
                           else if x = c then e
                           else if x = e then b
                           else if x = b then c
                           else x) =
                          c then b
                       else if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               b then e
                       else if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               e then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               a then c
                       else if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               c then d
                       else if x = c then e
                       else if x = e then b
                       else if x = b then c
                       else x) =
                      d then c
                   else if (if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               c then b
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    b then e
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    e then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then a
                   else if (if (if (if x = c
                                    then e
                                    else if x = e
                                         then b
                                         else if x = b then c else x) =
                                   d then a
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        a then c
                                else if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        c then d
                                else if x = c then e
                                else if x = e then b
                                else if x = b then c
                                else x) =
                               c then b
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    b then e
                            else if (if (if x = c
                                         then e
                                         else if x = e
                                              then b
                                              else if x = b
                                                   then c
                                                   else x) =
                                        d then a
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             a then c
                                     else if (if x = c
                                              then e
                                              else if x = e
                                                   then b
                                                   else if x = b
                                                        then c
                                                        else x) =
                                             c then d
                                     else if x = c then e
                                     else if x = e then b
                                     else if x = b then c
                                     else x) =
                                    e then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           a then d
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           c then b
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           b then e
                   else if (if (if x = c
                                then e
                                else if x = e
                                     then b
                                     else if x = b then c else x) =
                               d then a
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    a then c
                            else if (if x = c
                                     then e
                                     else if x = e
                                          then b
                                          else if x = b then c else x) =
                                    c then d
                            else if x = c then e
                            else if x = e then b
                            else if x = b then c
                            else x) =
                           e then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           d then a
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           a then c
                   else if (if x = c
                            then e
                            else if x = e
                                 then b
                                 else if x = b then c else x) =
                           c then d
                   else if x = c then e
                   else if x = e then b
                   else if x = b then c
                   else x) [32]
              proof
                assume ~(x = e) [33];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,17,21,25,29,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = e")),12,11,10,9,8,7,6,5,4,3,17,21,25,29,30,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = d")),12,11,10,9,8,7,6,5,4,3,17,21,25,26,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = c")),12,11,10,9,8,7,6,5,4,3,17,21,22,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = b")),12,11,10,9,8,7,6,5,4,3,17,18,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = a")),12,11,10,9,8,7,6,5,4,3,14,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; three_cycle]),12,11,10,9,8,7,6,5,4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Same identity but stated using inverse *)
let THREE_CYCLE_COMMUTATOR = Miz3_inline.prove
 (`!a b c d e:A.
     ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(a = e) /\
     ~(b = c) /\ ~(b = d) /\ ~(b = e) /\
     ~(c = d) /\ ~(c = e) /\
     ~(d = e)
     ==> three_cycle a b c =
         (inverse(three_cycle d a c)) o
         (inverse(three_cycle c e b)) o
         (three_cycle d a c) o
         (three_cycle c e b)`,
  ("@binding:Library/permutations.ml:653:4:THREE_CYCLE_COMMUTATOR:0", {miz|!(a:A) b c d e. (~(a = b) /\
~(a = c) /\
~(a = d) /\
~(a = e) /\
~(b = c) /\
~(b = d) /\
~(b = e) /\
~(c = d) /\
~(c = e) /\
~(d = e)
==> three_cycle a b c =
    inverse (three_cycle d a c) o
    inverse (three_cycle c e b) o
    three_cycle d a c o
    three_cycle c e b)
proof
  let a b c d e be A;
  assume ~(a = b) /\
  ~(a = c) /\
  ~(a = d) /\
  ~(a = e) /\
  ~(b = c) /\
  ~(b = d) /\
  ~(b = e) /\
  ~(c = d) /\
  ~(c = e) /\
  ~(d = e) [hyp];
  inverse (three_cycle d a c) = three_cycle d c a [first]
  proof
    ~(d = a) /\ ~(a = c) /\ ~(d = c) [sufficient] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC THREE_CYCLE_INVERSE, sufficient;
  three_cycle a b c =
  three_cycle d c a o
  inverse (three_cycle c e b) o
  three_cycle d a c o
  three_cycle c e b [second]
  proof
    inverse (three_cycle c e b) = three_cycle c b e [first2]
    proof
      ~(c = e) /\ ~(e = b) /\ ~(c = b) [sufficient2] by ASM_MESON_TAC [], hyp;
    qed by MATCH_MP_TAC THREE_CYCLE_INVERSE, sufficient2;
    three_cycle a b c =
    three_cycle d c a o
    three_cycle c b e o
    three_cycle d a c o
    three_cycle c e b [second2] by MATCH_MP_TAC THREE_CYCLE_AS_COMMUTATOR, hyp;
  qed by SUBGOAL_THEN
    `inverse(three_cycle c e (b:A)) = three_cycle c b e`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN
  `inverse(three_cycle d a (c:A)) = three_cycle d c a`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* A 3-cycle is nontrivial (not the identity) *)
let THREE_CYCLE_NOT_I = Miz3_inline.prove
 (`!a b c:A. ~(a = b) /\ ~(b = c) /\ ~(a = c)
             ==> ~(three_cycle a b c = I)`,
  ("@binding:Library/permutations.ml:674:4:THREE_CYCLE_NOT_I:0", {miz|!(a:A) b c. (~(a = b) /\ ~(b = c) /\ ~(a = c) ==> ~(three_cycle a b c = I)) by (REWRITE_TAC [FUN_EQ_THM; three_cycle; I_THM] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Permutations as transposition sequences.                                  *)
(* ------------------------------------------------------------------------- *)

let swapseq_RULES,swapseq_INDUCT,swapseq_CASES = new_inductive_definition
 `(swapseq 0 I) /\
  (!a b p n. swapseq n p /\ ~(a = b) ==> swapseq (SUC n) (swap(a,b) o p))`;;

let permutation = new_definition
 `permutation p <=> ?n. swapseq n p`;;

(* ------------------------------------------------------------------------- *)
(* Some closure properties of the set of permutations, with lengths.         *)
(* ------------------------------------------------------------------------- *)

let SWAPSEQ_I = (Miz3_inline.theorem "@binding:Library/permutations.ml:694:4:SWAPSEQ_I:0" {miz|(swapseq :num->(?168013->?168013)->bool) 0 I [1] by MIZ3_HOL_RULE (CONJUNCT1 swapseq_RULES);
|miz});;

let PERMUTATION_I = Miz3_inline.prove
 (`permutation I`,
  ("@binding:Library/permutations.ml:696:4:PERMUTATION_I:0", {miz|(permutation :(?168031->?168031)->bool) I by (REWRITE_TAC [permutation] THEN MESON_TAC [SWAPSEQ_I]);
|miz}));;

let SWAPSEQ_SWAP = Miz3_inline.prove
 (`!a b. swapseq (if a = b then 0 else 1) (swap(a,b))`,
  ("@binding:Library/permutations.ml:700:4:SWAPSEQ_SWAP:0", {miz|(!(a :?168054). !b. swapseq (if a = b then 0 else 1) (swap (a,b))) [1]
proof
  let a b be ?168054;
  a = b ==> swapseq 0 (swap (a,b)) [2]
  proof
    assume a = b [3];
    swapseq 0 (swap (b,b)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [swapseq_RULES; I_O_ID; SWAPSEQ_I; SWAP_REFL]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "1")]),3,4;
  ~(a = b) ==> swapseq 1 (swap (a,b)) [5]
  proof
    assume ~(a = b) [6];
    swapseq (SUC 0) (swap (a,b)) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [swapseq_RULES; I_O_ID; SWAPSEQ_I; SWAP_REFL]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "1")]),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
|miz}));;

let PERMUTATION_SWAP = Miz3_inline.prove
 (`!a b. permutation(swap(a,b))`,
  ("@binding:Library/permutations.ml:705:4:PERMUTATION_SWAP:0", {miz|!(a:?168071) b. (permutation (swap (a,b))) by (REWRITE_TAC [permutation] THEN MESON_TAC [SWAPSEQ_SWAP]);
|miz}));;

let SWAPSEQ_COMPOSE = Miz3_inline.prove
 (`!n p m q. swapseq n p /\ swapseq m q ==> swapseq (n + m) (p o q)`,
  ("@binding:Library/permutations.ml:709:4:SWAPSEQ_COMPOSE:0", {miz|!n (p:?168101->?168101) m q. (swapseq n p /\ swapseq m q ==> swapseq (n + m) (p o q))
proof
  (forall m (q :?168101->?168101).
       swapseq m (q :?168101->?168101)
       ==> swapseq (0 + m) (I o (q :?168101->?168101))) /\
  (forall a b p n.
       (forall m (q :?168101->?168101).
            swapseq m (q :?168101->?168101)
            ==> swapseq (n + m) (p o (q :?168101->?168101))) /\
       ~(a = b)
       ==> (forall m (q :?168101->?168101).
                swapseq m (q :?168101->?168101)
                ==> swapseq (SUC n + m)
                    ((swap (a,b) o p) o (q :?168101->?168101)))) [sufficient2] by (REWRITE_TAC [ADD_CLAUSES; I_O_ID; GSYM o_ASSOC] THEN MESON_TAC [swapseq_RULES]);
  forall n (p :?168101->?168101).
      swapseq n (p :?168101->?168101)
      ==> (forall m q.
               swapseq m q
               ==> swapseq (n + m) ((p :?168101->?168101) o q)) [sufficient] by MATCH_MP_TAC swapseq_INDUCT, sufficient2;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ], sufficient;
|miz}));;

let PERMUTATION_COMPOSE = Miz3_inline.prove
 (`!p q. permutation p /\ permutation q ==> permutation(p o q)`,
  ("@binding:Library/permutations.ml:716:4:PERMUTATION_COMPOSE:0", {miz|!(p:?168129->?168129) q. (permutation p /\ permutation q ==> permutation (p o q)) by (REWRITE_TAC [permutation] THEN MESON_TAC [SWAPSEQ_COMPOSE]);
|miz}));;

let SWAPSEQ_ENDSWAP = Miz3_inline.prove
 (`!n p a b:A. swapseq n p /\ ~(a = b) ==> swapseq (SUC n) (p o swap(a,b))`,
  ("@binding:Library/permutations.ml:720:4:SWAPSEQ_ENDSWAP:0", {miz|!n (p:A->A) a b. (swapseq n p /\ ~(a = b) ==> swapseq (SUC n) (p o swap (a,b)))
proof
  (!(a :A). forall b. ~(a = b) ==> swapseq (SUC 0) (I o swap (a,b))) /\
  (!(a :A).
   forall b p n.
       (!(a :A). forall b. ~(a = b) ==> swapseq (SUC n) (p o swap (a,b))) /\
       ~(a = b)
       ==> (forall a' b'.
                ~(a' = b')
                ==> swapseq (SUC (SUC n))
                    ((swap (a,b) o p) o swap (a',b')))) [sufficient2] by (REWRITE_TAC [I_O_ID; GSYM o_ASSOC] THEN MESON_TAC [o_ASSOC; swapseq_RULES; I_O_ID]);
  forall n (p :A->A).
      swapseq n (p :A->A)
      ==> (forall a b.
               ~(a = b) ==> swapseq (SUC n) ((p :A->A) o swap (a,b))) [sufficient] by MATCH_MP_TAC swapseq_INDUCT, sufficient2;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ], sufficient;
|miz}));;

let SWAPSEQ_INVERSE_EXISTS = Miz3_inline.prove
 (`!n p:A->A. swapseq n p ==> ?q. swapseq n q /\ p o q = I /\ q o p = I`,
  ("@binding:Library/permutations.ml:726:4:SWAPSEQ_INVERSE_EXISTS:0", {miz|!n (p:A->A). (swapseq n p ==> (exists q. swapseq n q /\ p o q = I /\ q o p = I))
proof
  (?(q :A->A). swapseq 0 q /\ I o q = I /\ q o I = I) /\
  (forall a b p n.
       (?(q :A->A). swapseq n q /\ p o q = I /\ q o p = I) /\ ~(a = b)
       ==> (?(q :A->A).
            swapseq (SUC n) q /\
            (swap (a,b) o p) o q = I /\
            q o swap (a,b) o p = I)) [sufficient]
  proof
    thus (?(q :A->A). swapseq 0 q /\ I o q = I /\ q o I = I) by MESON_TAC [I_O_ID; swapseq_RULES];
    thus forall a b p n.
        (?(q :A->A). swapseq n q /\ p o q = I /\ q o p = I) /\ ~(a = b)
        ==> (?(q :A->A).
             swapseq (SUC n) q /\
             (swap (a,b) o p) o q = I /\
             q o swap (a,b) o p = I)
    proof
      now [sufficient2]
        let q p be A->A;
        let n be num;
        let a b be A;
        assume swapseq n q [hyp];
        assume p o q = I [hyp2];
        assume q o p = I [hyp3];
        assume ~(a = b) [hyp4];
        thus exists q.
            swapseq (SUC n) q /\
            (swap (a,b) o p) o q = I /\
            q o swap (a,b) o p = I
        proof
          swapseq (SUC n) (q o swap (a,b))
          ==> (exists q.
                   swapseq (SUC n) q /\
                   (swap (a,b) o p) o q = I /\
                   q o swap (a,b) o p = I) [sufficient4]
          proof
            assume swapseq (SUC n) (q o swap (a,b)) [hyp5];
            take q o swap (a,b);
            swap (a,b) o p o q o swap (a,b) = I /\
            q o swap (a,b) o swap (a,b) o p = I [sufficient5] by (GEN_REWRITE_TAC ((o) ((o) BINOP_CONV LAND_CONV) RAND_CONV) [o_ASSOC] THEN ASM_REWRITE_TAC [SWAP_IDEMPOTENT; I_O_ID]), hyp, hyp2, hyp3, hyp4, hyp5;
          qed by ASM_REWRITE_TAC [GSYM o_ASSOC], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
          (swapseq n q /\ ~(a = b) ==> swapseq (SUC n) (q o swap (a,b)))
          ==> (exists q.
                   swapseq (SUC n) q /\
                   (swap (a,b) o p) o q = I /\
                   q o swap (a,b) o p = I) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient4;
        qed by MP_TAC
          (SPECL
             [`n:num`;
             `q:A->A`;
             `a:A`;
             `b:A`] SWAPSEQ_ENDSWAP), hyp, hyp2, hyp3, hyp4, sufficient3;
      end;
    qed by REPEAT STRIP_TAC, sufficient2;
  end;
qed by MATCH_MP_TAC swapseq_INDUCT, sufficient;
|miz}));;

let SWAPSEQ_INVERSE = Miz3_inline.prove
 (`!n p. swapseq n p ==> swapseq n (inverse p)`,
  ("@binding:Library/permutations.ml:738:4:SWAPSEQ_INVERSE:0", {miz|!n (p:?168252->?168252). (swapseq n p ==> swapseq n (inverse p)) by MESON_TAC [SWAPSEQ_INVERSE_EXISTS; INVERSE_UNIQUE_o];
|miz}));;

let PERMUTATION_INVERSE = Miz3_inline.prove
 (`!p. permutation p ==> permutation(inverse p)`,
  ("@binding:Library/permutations.ml:742:4:PERMUTATION_INVERSE:0", {miz|!(p:?168267->?168267). (permutation p ==> permutation (inverse p)) by (REWRITE_TAC [permutation] THEN MESON_TAC [SWAPSEQ_INVERSE]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The identity map only has even transposition sequences.                   *)
(* ------------------------------------------------------------------------- *)

let SYMMETRY_LEMMA = Miz3_inline.prove
 (`(!a b c d. P a b c d ==> P a b d c) /\
   (!a b c d. ~(a = b) /\ ~(c = d) /\
              (a = c /\ b = d \/ a = c /\ ~(b = d) \/ ~(a = c) /\ b = d \/
               ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
              ==> P a b c d)
   ==> (!a b c d:A. ~(a = b) /\ ~(c = d) ==> P a b c d)`,
  ("@binding:Library/permutations.ml:750:4:SYMMETRY_LEMMA:0", {miz|parameter P be A->A->A->A->bool;
(!a b c d. P a b c d ==> P a b d c) /\
(!a b c d.
     ~(a = b) /\
     ~(c = d) /\
     (a = c /\ b = d \/
      a = c /\ ~(b = d) \/
      ~(a = c) /\ b = d \/
      ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
     ==> P a b c d)
==> (!a b c d. ~(a = b) /\ ~(c = d) ==> P a b c d) [1]
proof
  !a b c d.
      ~(c = d)
      ==> ~(a = b)
      ==> (!a b c d.
               ~(a = b) /\
               ~(c = d) /\
               (a = c /\ b = d \/
                a = c /\ ~(b = d) \/
                ~(a = c) /\ b = d \/
                ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
               ==> P a b c d)
      ==> (!a b c d. P a b c d ==> P a b d c)
      ==> P a b c d [2]
  proof
    let a b c d be A;
    assume ~(c = d) [3];
    assume ~(a = b) [4];
    assume !a b c d.
               ~(a = b) /\
               ~(c = d) /\
               (a = c /\ b = d \/
                a = c /\ ~(b = d) \/
                ~(a = c) /\ b = d \/
                ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
               ==> P a b c d [5];
    assume !a b c d. P a b c d ==> P a b d c [6];
    b = d ==> b = c ==> a = d ==> a = c ==> P a b c d [7]
    proof
      assume b = d [8];
      assume b = c [9];
      assume a = d [10];
      assume a = c [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,11,10,9,8;
    ~(b = d) ==> b = c ==> a = d ==> a = c ==> P a b c d [12]
    proof
      assume ~(b = d) [13];
      assume b = c [14];
      assume a = d [15];
      assume a = c [16];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,16,15,14,13;
    b = d ==> ~(b = c) ==> a = d ==> a = c ==> P a b c d [17]
    proof
      assume b = d [18];
      assume ~(b = c) [19];
      assume a = d [20];
      assume a = c [21];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,21,20,19,18;
    ~(b = d) ==> ~(b = c) ==> a = d ==> a = c ==> P a b c d [22]
    proof
      assume ~(b = d) [23];
      assume ~(b = c) [24];
      assume a = d [25];
      assume a = c [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,26,25,24,23;
    b = d ==> b = c ==> ~(a = d) ==> a = c ==> P a b c d [27]
    proof
      assume b = d [28];
      assume b = c [29];
      assume ~(a = d) [30];
      assume a = c [31];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,31,30,29,28;
    ~(b = d) ==> b = c ==> ~(a = d) ==> a = c ==> P a b c d [32]
    proof
      assume ~(b = d) [33];
      assume b = c [34];
      assume ~(a = d) [35];
      assume a = c [36];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,36,35,34,33;
    b = d ==> ~(b = c) ==> ~(a = d) ==> a = c ==> P a b c d [37]
    proof
      assume b = d [38];
      assume ~(b = c) [39];
      assume ~(a = d) [40];
      assume a = c [41];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,41,40,39,38;
    ~(b = d) ==> ~(b = c) ==> ~(a = d) ==> a = c ==> P a b c d [42]
    proof
      assume ~(b = d) [43];
      assume ~(b = c) [44];
      assume ~(a = d) [45];
      assume a = c [46];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,46,45,44,43;
    b = d ==> b = c ==> a = d ==> ~(a = c) ==> P a b c d [47]
    proof
      assume b = d [48];
      assume b = c [49];
      assume a = d [50];
      assume ~(a = c) [51];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,51,50,49,48;
    ~(b = d) ==> b = c ==> a = d ==> ~(a = c) ==> P a b c d [52]
    proof
      assume ~(b = d) [53];
      assume b = c [54];
      assume a = d [55];
      assume ~(a = c) [56];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,56,55,54,53;
    b = d ==> ~(b = c) ==> a = d ==> ~(a = c) ==> P a b c d [57]
    proof
      assume b = d [58];
      assume ~(b = c) [59];
      assume a = d [60];
      assume ~(a = c) [61];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,61,60,59,58;
    ~(b = d) ==> ~(b = c) ==> a = d ==> ~(a = c) ==> P a b c d [62]
    proof
      assume ~(b = d) [63];
      assume ~(b = c) [64];
      assume a = d [65];
      assume ~(a = c) [66];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,66,65,64,63;
    b = d ==> b = c ==> ~(a = d) ==> ~(a = c) ==> P a b c d [67]
    proof
      assume b = d [68];
      assume b = c [69];
      assume ~(a = d) [70];
      assume ~(a = c) [71];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,71,70,69,68;
    ~(b = d) ==> b = c ==> ~(a = d) ==> ~(a = c) ==> P a b c d [72]
    proof
      assume ~(b = d) [73];
      assume b = c [74];
      assume ~(a = d) [75];
      assume ~(a = c) [76];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,76,75,74,73;
    b = d ==> ~(b = c) ==> ~(a = d) ==> ~(a = c) ==> P a b c d [77]
    proof
      assume b = d [78];
      assume ~(b = c) [79];
      assume ~(a = d) [80];
      assume ~(a = c) [81];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,81,80,79,78;
    ~(b = d) ==> ~(b = c) ==> ~(a = d) ==> ~(a = c) ==> P a b c d [82]
    proof
      assume ~(b = d) [83];
      assume ~(b = c) [84];
      assume ~(a = d) [85];
      assume ~(a = c) [86];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,86,85,84,83;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 16 (MAP_EVERY ASM_CASES_TAC
  [parse_term "a:A = c";
  parse_term "a:A = d";
  parse_term "b:A = c";
  parse_term "b:A = d"]),6,5,4,3,7,12,17,22,27,32,37,42,47,52,57,62,67,72,77,82;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SWAP_GENERAL = Miz3_inline.prove
 (`!a b c d:A.
        ~(a = b) /\ ~(c = d)
        ==> swap(a,b) o swap(c,d) = I \/
            ?x y z. ~(x = a) /\ ~(y = a) /\ ~(z = a) /\ ~(x = y) /\
                    swap(a,b) o swap(c,d) = swap(x,y) o swap(a,z)`,
  ("@binding:Library/permutations.ml:761:4:SWAP_GENERAL:0", {miz|!(a:A) b c d. (~(a = b) /\ ~(c = d)
==> swap (a,b) o swap (c,d) = I \/
    (exists x y z.
         ~(x = a) /\
         ~(y = a) /\
         ~(z = a) /\
         ~(x = y) /\
         swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z)))
proof
  (!(a :A).
   forall b c d.
       swap (a,b) o swap (c,d) = I \/
       (exists x y z.
            ~(x = a) /\
            ~(y = a) /\
            ~(z = a) /\
            ~(x = y) /\
            swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
       ==> swap (a,b) o swap (d,c) = I \/
           (exists x y z.
                ~(x = a) /\
                ~(y = a) /\
                ~(z = a) /\
                ~(x = y) /\
                swap (a,b) o swap (d,c) = swap (x,y) o swap (a,z))) /\
  (!(a :A).
   forall b c d.
       ~(a = b) /\
       ~(c = d) /\
       (a = c /\ b = d \/
        a = c /\ ~(b = d) \/
        ~(a = c) /\ b = d \/
        ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
       ==> swap (a,b) o swap (c,d) = I \/
           (exists x y z.
                ~(x = a) /\
                ~(y = a) /\
                ~(z = a) /\
                ~(x = y) /\
                swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))) [sufficient]
  proof
    thus (!(a :A).
     forall b c d.
         swap (a,b) o swap (c,d) = I \/
         (exists x y z.
              ~(x = a) /\
              ~(y = a) /\
              ~(z = a) /\
              ~(x = y) /\
              swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
         ==> swap (a,b) o swap (d,c) = I \/
             (exists x y z.
                  ~(x = a) /\
                  ~(y = a) /\
                  ~(z = a) /\
                  ~(x = y) /\
                  swap (a,b) o swap (d,c) = swap (x,y) o swap (a,z))) by REWRITE_TAC [SWAP_SYM];
    thus (!(a :A).
     forall b c d.
         ~(a = b) /\
         ~(c = d) /\
         (a = c /\ b = d \/
          a = c /\ ~(b = d) \/
          ~(a = c) /\ b = d \/
          ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d))
         ==> swap (a,b) o swap (c,d) = I \/
             (exists x y z.
                  ~(x = a) /\
                  ~(y = a) /\
                  ~(z = a) /\
                  ~(x = y) /\
                  swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z)))
    proof
      now [branch]
        let b c d a be A;
        assume ~(a = b) [hyp];
        assume ~(c = d) [hyp2];
        assume a = c [hyp3];
        assume b = d [hyp4];
        thus swap (a,b) o swap (c,d) = I \/
        (exists x y z.
             ~(x = a) /\
             ~(y = a) /\
             ~(z = a) /\
             ~(x = y) /\
             swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
        proof
          swap (c,d) o swap (c,d) = I \/
          (exists x y z.
               ~(x = c) /\
               ~(y = c) /\
               ~(z = c) /\
               ~(x = y) /\
               swap (c,d) o swap (c,d) = swap (x,y) o swap (c,z)) [sufficient2] by MESON_TAC [SWAP_IDEMPOTENT], hyp2, hyp2;
        qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp, hyp2, hyp3, hyp4, sufficient2;
      end;
      now [branch2]
        let b c d a be A;
        assume ~(a = b) [hyp5];
        assume ~(c = d) [hyp6];
        assume a = c [hyp7];
        assume ~(b = d) [hyp8];
        thus swap (a,b) o swap (c,d) = I \/
        (exists x y z.
             ~(x = a) /\
             ~(y = a) /\
             ~(z = a) /\
             ~(x = y) /\
             swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
        proof
          now [sufficient3]
            assume ~(c = b) [hyp9];
            thus swap (c,b) o swap (c,d) = I \/
            (exists x y z.
                 ~(x = c) /\
                 ~(y = c) /\
                 ~(z = c) /\
                 ~(x = y) /\
                 swap (c,b) o swap (c,d) = swap (x,y) o swap (c,z))
            proof
              exists x y z.
                  ~(x = c) /\
                  ~(y = c) /\
                  ~(z = c) /\
                  ~(x = y) /\
                  swap (c,b) o swap (c,d) = swap (x,y) o swap (c,z) [sufficient4] by (MAP_EVERY EXISTS_TAC [`b:A`; `d:A`; `b:A`] THEN ASM_MESON_TAC [SWAP_COMMON]), hyp9, hyp6, hyp8;
            qed by DISJ2_TAC, hyp9, hyp6, hyp8, sufficient4;
          end;
        qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp5, hyp6, hyp7, hyp8, sufficient3;
      end;
      now [branch3]
        let b c d a be A;
        assume ~(a = b) [hyp10];
        assume ~(c = d) [hyp11];
        assume ~(a = c) [hyp12];
        assume b = d [hyp13];
        thus swap (a,b) o swap (c,d) = I \/
        (exists x y z.
             ~(x = a) /\
             ~(y = a) /\
             ~(z = a) /\
             ~(x = y) /\
             swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
        proof
          now [sufficient5]
            assume ~(a = d) [hyp14];
            thus swap (a,d) o swap (c,d) = I \/
            (exists x y z.
                 ~(x = a) /\
                 ~(y = a) /\
                 ~(z = a) /\
                 ~(x = y) /\
                 swap (a,d) o swap (c,d) = swap (x,y) o swap (a,z))
            proof
              exists x y z.
                  ~(x = a) /\
                  ~(y = a) /\
                  ~(z = a) /\
                  ~(x = y) /\
                  swap (a,d) o swap (c,d) = swap (x,y) o swap (a,z) [sufficient6] by (MAP_EVERY EXISTS_TAC [`c:A`; `d:A`; `c:A`] THEN ASM_MESON_TAC [SWAP_COMMON']), hyp14, hyp11, hyp12;
            qed by DISJ2_TAC, hyp14, hyp11, hyp12, sufficient6;
          end;
        qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp10, hyp11, hyp12, hyp13, sufficient5;
      end;
      now [branch4]
        let b c d a be A;
        assume ~(a = b) [hyp15];
        assume ~(c = d) [hyp16];
        assume ~(a = c) [hyp17];
        assume ~(a = d) [hyp18];
        assume ~(b = c) [hyp19];
        assume ~(b = d) [hyp20];
        thus swap (a,b) o swap (c,d) = I \/
        (exists x y z.
             ~(x = a) /\
             ~(y = a) /\
             ~(z = a) /\
             ~(x = y) /\
             swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
        proof
          exists x y z.
              ~(x = a) /\
              ~(y = a) /\
              ~(z = a) /\
              ~(x = y) /\
              swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z) [sufficient7] by (MAP_EVERY EXISTS_TAC [`c:A`; `d:A`; `b:A`] THEN ASM_MESON_TAC [SWAP_INDEPENDENT]), hyp15, hyp16, hyp17, hyp18, hyp19, hyp20;
        qed by DISJ2_TAC, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, sufficient7;
      end;
    qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
  end;
qed by MATCH_MP_TAC SYMMETRY_LEMMA, sufficient;
|miz}));;

let FIXING_SWAPSEQ_DECREASE = Miz3_inline.prove
 (`!n p a b:A.
      swapseq n p /\ ~(a = b) /\ (swap(a,b) o p) a = a
      ==> ~(n = 0) /\ swapseq (n - 1) (swap(a,b) o p)`,
  ("@binding:Library/permutations.ml:778:4:FIXING_SWAPSEQ_DECREASE:0", {miz|!n (p:A->A) a b. (swapseq n p /\ ~(a = b) /\ (swap (a,b) o p) a = a
==> ~(n = 0) /\ swapseq (n - 1) (swap (a,b) o p))
proof
  (!(p :A->A).
   forall a b.
       swapseq 0 p /\ ~(a = b) /\ (swap (a,b) o p) a = a
       ==> ~(0 = 0) /\ swapseq (0 - 1) (swap (a,b) o p)) [base]
  proof
    let p be A->A;
    let a b be A;
    now [sufficient3]
      assume p = I [hyp];
      thus ~(a = b) /\ (swap (a,b) o p) a = a ==> false by (ASM_REWRITE_TAC [I_THM; o_THM; swap] THEN MESON_TAC []), hyp;
    end;
    ~(p = I /\ ~(a = b) /\ (swap (a,b) o p) a = a) [sufficient2] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient3;
    (0 = 0 /\ p = I \/
     (exists a b p' n.
          0 = SUC n /\ p = swap (a,b) o p' /\ swapseq n p' /\ ~(a = b))) /\
    ~(a = b) /\
    (swap (a,b) o p) a = a
    ==> ~(0 = 0) /\ swapseq (0 - 1) (swap (a,b) o p) [sufficient] by REWRITE_TAC [NOT_SUC], sufficient2;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [swapseq_CASES], sufficient;
  now [step]
    let n be num;
    assume (!(p :A->A).
     forall a b.
         swapseq n p /\ ~(a = b) /\ (swap (a,b) o p) a = a
         ==> ~(n = 0) /\ swapseq (n - 1) (swap (a,b) o p)) [hyp2];
    thus (!(p :A->A).
     forall a b.
         swapseq (SUC n) p /\ ~(a = b) /\ (swap (a,b) o p) a = a
         ==> ~(SUC n = 0) /\ swapseq (SUC n - 1) (swap (a,b) o p))
    proof
      let p be A->A;
      let a b be A;
      now [sufficient7]
        let m be num;
        let q be A->A;
        let c d be A;
        thus (SUC n = SUC m /\ p = swap (c,d) o q /\ swapseq m q /\ ~(c = d)) /\
        ~(a = b) /\
        (swap (a,b) o p) a = a
        ==> swapseq (SUC n - 1) (swap (a,b) o p)
        proof
          now [sufficient9]
            assume n = m [hyp3];
            thus p = swap (c,d) o q /\
            swapseq m q /\
            ~(c = d) /\
            ~(a = b) /\
            (swap (a,b) o p) a = a
            ==> swapseq (SUC n - 1) (swap (a,b) o p)
            proof
              now [sufficient11]
                assume p = swap (c,d) o q [hyp4];
                thus swapseq n q /\ ~(c = d) /\ ~(a = b) /\ (swap (a,b) o p) a = a
                ==> swapseq (SUC n - 1) (swap (a,b) o p)
                proof
                  swapseq n q /\
                  ~(c = d) /\
                  ~(a = b) /\
                  ((swap (a,b) o swap (c,d)) o q) a = a
                  ==> swapseq (SUC n - 1) ((swap (a,b) o swap (c,d)) o q) [sufficient13]
                  proof
                    assume swapseq n q /\
                    ~(c = d) /\
                    ~(a = b) /\
                    ((swap (a,b) o swap (c,d)) o q) a = a [hyp5];
                    swapseq (SUC n - 1) (I o q) [first] by ASM_REWRITE_TAC [I_O_ID; SUC_SUB1; LEFT_IMP_EXISTS_THM], hyp5;
                    (exists x y z.
                         ~(x = a) /\
                         ~(y = a) /\
                         ~(z = a) /\
                         ~(x = y) /\
                         swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
                    ==> swapseq (SUC n - 1) ((swap (a,b) o swap (c,d)) o q) [second]
                    proof
                      forall x y z.
                          ~(x = a) /\
                          ~(y = a) /\
                          ~(z = a) /\
                          ~(x = y) /\
                          swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z)
                          ==> swapseq n ((swap (a,b) o swap (c,d)) o q) [sufficient16]
                      proof
                        let x y z be A;
                        now [sufficient17]
                          assume ~(x = a) [hyp7];
                          assume ~(y = a) [hyp8];
                          assume ~(z = a) [hyp9];
                          assume ~(x = y) [hyp10];
                          thus swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z)
                          ==> swapseq n ((swap (a,b) o swap (c,d)) o q)
                          proof
                            now [sufficient18]
                              assume ((swap (x,y) o swap (a,z)) o q) a = a [hyp11];
                              thus swapseq n ((swap (x,y) o swap (a,z)) o q)
                              proof
                                swapseq n q /\ ~(a = z) /\ (swap (a,z) o q) a = a
                                ==> ~(n = 0) /\ swapseq (n - 1) (swap (a,z) o q) [fact] by SPECL [`q:A->A`; `a:A`; `z:A`], hyp2;
                                swapseq n q /\ ~(a = z) /\ (swap (a,z) o q) a = a [first2]
                                proof
                                  (swap (x,y) o swap (a,z) o q) a = a ==> (swap (a,z) o q) a = a [sufficient22]
                                  proof
                                    set r = swap (a,z) o q [definition];
                                    swap (a,z) o q = r [fold] by SYM, definition;
                                    (swap (x,y) o r) a = a ==> r a = a [result] by (ASM_REWRITE_TAC [FUN_EQ_THM; o_THM; swap] THEN ASM_MESON_TAC []), hyp5, hyp7, hyp8, hyp9, hyp10, fold;
                                  qed by SUBS, definition, result;
                                  ((swap (x,y) o swap (a,z)) o q) a = a ==> (swap (a,z) o q) a = a [sufficient21] by REWRITE_TAC [GSYM o_ASSOC], sufficient22;
                                  (swap (a,z) o q) a = a [sufficient20] by MATCH_MP_TAC, sufficient21, hyp11;
                                qed by ASM_REWRITE_TAC [], hyp5, hyp11, hyp7, hyp8, hyp9, hyp10, sufficient20;
                                ~(n = 0) /\ swapseq (n - 1) (swap (a,z) o q)
                                ==> swapseq n ((swap (x,y) o swap (a,z)) o q) [second2]
                                proof
                                  ~(0 = 0) /\ swapseq (0 - 1) (swap (a,z) o q)
                                  ==> swapseq 0 ((swap (x,y) o swap (a,z)) o q) [base2] by REWRITE_TAC [NOT_SUC; SUC_SUB1; GSYM o_ASSOC];
                                  now [step3]
                                    let n' be num;
                                    assume ~(n' = 0) /\ swapseq (n' - 1) (swap (a,z) o q)
                                    ==> swapseq n' ((swap (x,y) o swap (a,z)) o q) [hyp12];
                                    thus ~(SUC n' = 0) /\ swapseq (SUC n' - 1) (swap (a,z) o q)
                                    ==> swapseq (SUC n') ((swap (x,y) o swap (a,z)) o q) by (REWRITE_TAC [NOT_SUC; SUC_SUB1; GSYM o_ASSOC] THEN ASM_MESON_TAC [swapseq_RULES]), hyp5, hyp11, hyp7, hyp8, hyp9, hyp10, hyp12;
                                  end;
                                  forall n.
                                      ~(n = 0) /\ swapseq (n - 1) (swap (a,z) o q)
                                      ==> swapseq n ((swap (x,y) o swap (a,z)) o q) [sufficient23] by INDUCT_TAC, base2, step3;
                                qed by SPEC_TAC (`n:num`, `n:num`), hyp5, hyp11, hyp7, hyp8, hyp9, hyp10, sufficient23;
                                (swapseq n q /\ ~(a = z) /\ (swap (a,z) o q) a = a
                                 ==> ~(n = 0) /\ swapseq (n - 1) (swap (a,z) o q))
                                ==> swapseq n ((swap (x,y) o swap (a,z)) o q) [sufficient19] by ANTS_TAC, hyp5, hyp11, hyp7, hyp8, hyp9, hyp10, first2, second2;
                              qed by MATCH_MP_TAC, sufficient19, fact;
                            end;
                          qed by DISCH_THEN SUBST_ALL_TAC, hyp2, hyp5, hyp7, hyp8, hyp9, hyp10, sufficient18;
                        end;
                      qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp2, hyp5, sufficient17;
                    qed by ASM_REWRITE_TAC [I_O_ID; SUC_SUB1; LEFT_IMP_EXISTS_THM], hyp2, hyp5, sufficient16;
                    swap (a,b) o swap (c,d) = I \/
                    (exists x y z.
                         ~(x = a) /\
                         ~(y = a) /\
                         ~(z = a) /\
                         ~(x = y) /\
                         swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z))
                    ==> swapseq (SUC n - 1) ((swap (a,b) o swap (c,d)) o q) [sufficient15] by DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC), hyp2, hyp5, first, second;
                    (~(a = b) /\ ~(c = d)
                     ==> swap (a,b) o swap (c,d) = I \/
                         (exists x y z.
                              ~(x = a) /\
                              ~(y = a) /\
                              ~(z = a) /\
                              ~(x = y) /\
                              swap (a,b) o swap (c,d) = swap (x,y) o swap (a,z)))
                    ==> swapseq (SUC n - 1) ((swap (a,b) o swap (c,d)) o q) [sufficient14] by ASM_REWRITE_TAC [], hyp2, hyp5, sufficient15;
                  qed by MP_TAC
                    (SPECL
                       [`a:A`; `b:A`; `c:A`; `d:A`]
                       SWAP_GENERAL), hyp2, hyp5, sufficient14;
                  swapseq n q /\
                  ~(c = d) /\
                  ~(a = b) /\
                  (swap (a,b) o swap (c,d) o q) a = a
                  ==> swapseq (SUC n - 1) (swap (a,b) o swap (c,d) o q) [sufficient12] by REWRITE_TAC [o_ASSOC], sufficient13;
                qed by FIRST_X_ASSUM SUBST_ALL_TAC, hyp2, hyp4, sufficient12;
              end;
              p = swap (c,d) o q /\
              swapseq n q /\
              ~(c = d) /\
              ~(a = b) /\
              (swap (a,b) o p) a = a
              ==> swapseq (SUC n - 1) (swap (a,b) o p) [sufficient10] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp2, sufficient11;
            qed by FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM), hyp2, hyp3, sufficient10;
          end;
          n = m /\
          p = swap (c,d) o q /\
          swapseq m q /\
          ~(c = d) /\
          ~(a = b) /\
          (swap (a,b) o p) a = a
          ==> swapseq (SUC n - 1) (swap (a,b) o p) [sufficient8] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp2, sufficient9;
        qed by REWRITE_TAC [SUC_INJ; GSYM CONJ_ASSOC], sufficient8;
      end;
      forall a' b' p' n'.
          (SUC n = SUC n' /\
           p = swap (a',b') o p' /\
           swapseq n' p' /\
           ~(a' = b')) /\
          ~(a = b) /\
          (swap (a,b) o p) a = a
          ==> swapseq (SUC n - 1) (swap (a,b) o p) [sufficient6] by MAP_EVERY X_GEN_TAC
        [`c:A`;
        `d:A`;
        `q:A->A`;
        `m:num`], hyp2, sufficient7;
      (exists a b p' n'.
           SUC n = SUC n' /\ p = swap (a,b) o p' /\ swapseq n' p' /\ ~(a = b)) /\
      ~(a = b) /\
      (swap (a,b) o p) a = a
      ==> swapseq (SUC n - 1) (swap (a,b) o p) [sufficient5] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM], sufficient6;
      (SUC n = 0 /\ p = I \/
       (exists a b p' n'.
            SUC n = SUC n' /\
            p = swap (a,b) o p' /\
            swapseq n' p' /\
            ~(a = b))) /\
      ~(a = b) /\
      (swap (a,b) o p) a = a
      ==> ~(SUC n = 0) /\ swapseq (SUC n - 1) (swap (a,b) o p) [sufficient4] by REWRITE_TAC [NOT_SUC], sufficient5;
    qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [swapseq_CASES], hyp2, sufficient4;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SWAPSEQ_IDENTITY_EVEN = Miz3_inline.prove
 (`!n. swapseq n (I:A->A) ==> EVEN n`,
  ("@binding:Library/permutations.ml:813:4:SWAPSEQ_IDENTITY_EVEN:0", {miz|!n. ((swapseq :num->(A->A)->bool) n I ==> EVEN n)
proof
  forall n.
      (forall m. m < n ==> (swapseq :num->(A->A)->bool) m I ==> EVEN m)
      ==> (swapseq :num->(A->A)->bool) n I
      ==> EVEN n [sufficient]
  proof
    let n be num;
    assume forall m. m < n ==> (swapseq :num->(A->A)->bool) m I ==> EVEN m [hyp];
    EVEN 0 [first] by REWRITE_TAC [EVEN; LEFT_IMP_EXISTS_THM];
    (?(a :A).
     exists b p n'.
         n = SUC n' /\ I = swap (a,b) o p /\ swapseq n' p /\ ~(a = b))
    ==> EVEN n [second]
    proof
      now [sufficient4]
        let m be num;
        let p be A->A;
        let a b be A;
        thus n = SUC m /\ I = swap (a,b) o p /\ swapseq m p /\ ~(a = b) ==> EVEN n
        proof
          now [sufficient5]
            assume SUC m = n [hyp3];
            assume swap (a,b) o p = I [hyp4];
            assume swapseq m p [hyp5];
            assume ~(b = a) [hyp6];
            thus EVEN n
            proof
              ~(m = 0) /\ (swapseq :num->(A->A)->bool) (m - 1) I ==> EVEN n [sufficient7]
              proof
                assume ~(m = 0) /\ (swapseq :num->(A->A)->bool) (m - 1) I [hyp7];
                m - 1 < n ==> (swapseq :num->(A->A)->bool) (m - 1) I ==> EVEN (m - 1) [fact] by SPEC `m - 1`, hyp;
                ~(0 = 0) ==> EVEN (0 - 1) ==> EVEN (SUC 0) [base] by REWRITE_TAC [SUC_SUB1; EVEN];
                now [step]
                  let m' be num;
                  thus ~(SUC m' = 0) ==> EVEN (SUC m' - 1) ==> EVEN (SUC (SUC m')) by REWRITE_TAC [SUC_SUB1; EVEN];
                end;
                forall m. ~(m = 0) ==> EVEN (m - 1) ==> EVEN (SUC m) [sufficient12] by INDUCT_TAC, base, step;
                ~(m = 0) ==> EVEN (m - 1) ==> EVEN (SUC m) [sufficient11] by SPEC_TAC (`m:num`, `m:num`), hyp4, hyp5, hyp6, hyp7, sufficient12;
                EVEN (m - 1) ==> EVEN (SUC m) [sufficient10] by MATCH_MP_TAC, sufficient11, hyp7;
                (m - 1 < SUC m
                 ==> (swapseq :num->(A->A)->bool) (m - 1) I
                 ==> EVEN (m - 1))
                ==> EVEN (SUC m) [sufficient9] by ASM_REWRITE_TAC [ARITH_RULE `m - 1 < SUC m`], hyp4, hyp5, hyp6, hyp7, sufficient10;
                (m - 1 < n ==> (swapseq :num->(A->A)->bool) (m - 1) I ==> EVEN (m - 1))
                ==> EVEN n [sufficient8] by UNDISCH_THEN `SUC m = n` ((o) SUBST_ALL_TAC SYM), hyp3, hyp4, hyp5, hyp6, hyp7, sufficient9;
              qed by MATCH_MP_TAC, sufficient8, fact;
              (swapseq m p /\ ~(a = b) /\ (swap (a,b) o p) a = a
               ==> ~(m = 0) /\ swapseq (m - 1) (swap (a,b) o p))
              ==> EVEN n [sufficient6] by ASM_REWRITE_TAC [I_THM], hyp, hyp3, hyp4, hyp5, hyp6, sufficient7;
            qed by MP_TAC
              (SPECL
                 [`m:num`;
                 `p:A->A`;
                 `a:A`;
                 `b:A`] FIXING_SWAPSEQ_DECREASE), hyp, hyp3, hyp4, hyp5, hyp6, sufficient6;
          end;
        qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), hyp, sufficient5;
      end;
      (!(a :A).
       forall b p n'.
           n = SUC n' /\ I = swap (a,b) o p /\ swapseq n' p /\ ~(a = b)
           ==> EVEN n) [sufficient3] by MAP_EVERY X_GEN_TAC
        [`a:A`;
        `b:A`;
        `p:A->A`;
        `m:num`], hyp, sufficient4;
    qed by REWRITE_TAC [EVEN; LEFT_IMP_EXISTS_THM], sufficient3;
    n = 0 /\ (I :A->A) = (I :A->A) \/
    (exists a b p n'.
         n = SUC n' /\
         (I :A->A) = swap (a,b) o p /\
         swapseq n' p /\
         ~(a = b))
    ==> EVEN n [sufficient2] by DISCH_THEN (DISJ_CASES_THEN2 ((o) SUBST_ALL_TAC CONJUNCT1) MP_TAC), hyp, first, second;
  qed by GEN_REWRITE_TAC LAND_CONV [swapseq_CASES], hyp, sufficient2;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Therefore we have a welldefined notion of parity.                         *)
(* ------------------------------------------------------------------------- *)

let evenperm = new_definition `evenperm(p) = EVEN(@n. swapseq n p)`;;

let SWAPSEQ_EVEN_EVEN = Miz3_inline.prove
 (`!m n p:A->A. swapseq m p /\ swapseq n p ==> (EVEN m <=> EVEN n)`,
  ("@binding:Library/permutations.ml:835:4:SWAPSEQ_EVEN_EVEN:0", {miz|!m n (p:A->A). (swapseq m p /\ swapseq n p ==> (EVEN m <=> EVEN n))
proof
  let m n be num;
  let p be A->A;
  assume swapseq m p /\ swapseq n p [hyp];
  swapseq m p [part] by MESON_TAC, hyp;
  swapseq n p [part2] by MESON_TAC, hyp;
  exists q. swapseq n q /\ p o q = I /\ q o p = I [fact] by MATCH_MP SWAPSEQ_INVERSE_EXISTS, part2;
  now [sufficient2]
    let q be A->A;
    assume swapseq n q [hyp2];
    assume p o q = I [hyp3];
    assume q o p = I [hyp4];
    thus EVEN m <=> EVEN n
    proof
      (swapseq :num->(A->A)->bool) (n + m) (q o p) <=>
      (swapseq :num->(A->A)->bool) (n + m) I [fact2] by AP_TERM `swapseq (n + m) :(A->A)->bool`, hyp4;
      (swapseq :num->(A->A)->bool) (n + m) I ==> (EVEN m <=> EVEN n) [sufficient4] by (DISCH_THEN ((o) MP_TAC (MATCH_MP SWAPSEQ_IDENTITY_EVEN)) THEN SIMP_TAC [EVEN_ADD]), part, hyp2, hyp3;
      ((swapseq :num->(A->A)->bool) (n + m) (q o p) <=>
       (swapseq :num->(A->A)->bool) (n + m) I)
      ==> (EVEN m <=> EVEN n) [sufficient3] by ASM_SIMP_TAC [SWAPSEQ_COMPOSE], part, hyp2, hyp3, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact2;
  end;
  (exists q. swapseq n q /\ p o q = I /\ q o p = I)
  ==> (EVEN m <=> EVEN n) [sufficient] by STRIP_TAC, part, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let EVENPERM_UNIQUE = Miz3_inline.prove
 (`!n p b. swapseq n p /\ EVEN n = b ==> evenperm p = b`,
  ("@binding:Library/permutations.ml:845:4:EVENPERM_UNIQUE:0", {miz|!n (p:?168783->?168783) b. (swapseq n p /\ (EVEN n <=> b) ==> (evenperm p <=> b)) by (REWRITE_TAC [evenperm] THEN MESON_TAC [SWAPSEQ_EVEN_EVEN]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And it has the expected composition properties.                           *)
(* ------------------------------------------------------------------------- *)

let EVENPERM_I = Miz3_inline.prove
 (`evenperm I = T`,
  ("@binding:Library/permutations.ml:853:4:EVENPERM_I:0", {miz|(evenperm :(?168799->?168799)->bool) I <=> true
proof
  exists n.
      (swapseq :num->(?168799->?168799)->bool) n I /\ (EVEN n <=> true) [sufficient] by MESON_TAC [swapseq_RULES; EVEN];
qed by MATCH_MP_TAC EVENPERM_UNIQUE, sufficient;
|miz}));;

let EVENPERM_ID = Miz3_inline.prove
 (`evenperm(\x:A. x)`,
  ("@binding:Library/permutations.ml:857:4:EVENPERM_ID:0", {miz|evenperm (\(x :A). x) by REWRITE_TAC [GSYM I_DEF; EVENPERM_I];
|miz}));;

let EVENPERM_SWAP = Miz3_inline.prove
 (`!a b:A. evenperm(swap(a,b)) = (a = b)`,
  ("@binding:Library/permutations.ml:861:4:EVENPERM_SWAP:0", {miz|!(a:A) b. (evenperm (swap (a,b)) <=> a = b)
proof
  let a b be A;
  exists n. swapseq n (swap (a,b)) /\ (EVEN n <=> a = b) [sufficient] by MESON_TAC
    [SWAPSEQ_SWAP;
    NUM_RED_CONV `EVEN 0`;
    NUM_RED_CONV `EVEN 1`];
qed by MATCH_MP_TAC EVENPERM_UNIQUE, sufficient;
|miz}));;

let EVENPERM_COMPOSE = Miz3_inline.prove
 (`!p q. permutation p /\ permutation q
         ==> evenperm (p o q) = (evenperm p = evenperm q)`,
  ("@binding:Library/permutations.ml:866:4:EVENPERM_COMPOSE:0", {miz|!(p:?168848->?168848) q. (permutation p /\ permutation q
==> (evenperm (p o q) <=> evenperm p <=> evenperm q))
proof
  (!(p :?168848->?168848).
   forall q n n'.
       swapseq n p /\ swapseq n' q
       ==> (evenperm (p o q) <=> evenperm p <=> evenperm q)) [sufficient2]
  proof
    let p q be ?168848->?168848;
    let n n' be num;
    now [sufficient3]
      assume swapseq n p /\ swapseq n' q [hyp];
      assume swapseq (n + n') (p o q) [hyp2];
      thus evenperm (p o q) <=> evenperm p <=> evenperm q by ASM_MESON_TAC [EVENPERM_UNIQUE; SWAPSEQ_COMPOSE; EVEN_ADD], hyp, hyp2;
    end;
  qed by DISCH_THEN
    (fun th -> then_ (ASSUME_TAC th) (ASSUME_TAC (MATCH_MP SWAPSEQ_COMPOSE th))), sufficient3;
  (!(p :?168848->?168848).
   forall q.
       (exists n n'. swapseq n p /\ swapseq n' q)
       ==> (evenperm (p o q) <=> evenperm p <=> evenperm q)) [sufficient] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [permutation; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient;
|miz}));;

let EVENPERM_INVERSE = Miz3_inline.prove
 (`!p. permutation p ==> evenperm(inverse p) = evenperm p`,
  ("@binding:Library/permutations.ml:875:4:EVENPERM_INVERSE:0", {miz|!(p:?168874->?168874). (permutation p ==> (evenperm (inverse p) <=> evenperm p))
proof
  now [sufficient2]
    let n be num;
    let p be ?168874->?168874;
    assume swapseq n p [hyp];
    thus evenperm (inverse p) <=> evenperm p
    proof
      exists n. swapseq n (inverse p) /\ (EVEN n <=> evenperm p) [sufficient3] by ASM_MESON_TAC [SWAPSEQ_INVERSE; EVENPERM_UNIQUE], hyp;
    qed by MATCH_MP_TAC EVENPERM_UNIQUE, sufficient3;
  end;
  (!(p :?168874->?168874).
   (exists n. swapseq n p) ==> (evenperm (inverse p) <=> evenperm p)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [permutation], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more abstract characterization of permutations.                         *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_BIJECTIVE = Miz3_inline.prove
 (`!p. permutation p ==> !y. ?!x. p(x) = y`,
  ("@binding:Library/permutations.ml:885:4:PERMUTATION_BIJECTIVE:0", {miz|!(p:?168902->?168902). (permutation p ==> (forall y. existsunique x. p x = y))
proof
  now [sufficient2]
    let n be num;
    let p be ?168902->?168902;
    let y be ?168902;
    assume swapseq n p [hyp];
    thus existsunique x. p x = y
    proof
      exists q. swapseq n q /\ p o q = I /\ q o p = I [fact] by MATCH_MP SWAPSEQ_INVERSE_EXISTS, hyp;
      (exists q. swapseq n q /\ p o q = I /\ q o p = I)
      ==> (existsunique x. p x = y) [sufficient3] by (REWRITE_TAC [FUN_EQ_THM; I_THM; o_THM; LEFT_IMP_EXISTS_THM] THEN MESON_TAC []);
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  (!(p :?168902->?168902).
   (exists n. swapseq n p) ==> (forall y. existsunique x. p x = y)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [permutation], sufficient;
|miz}));;

let PERMUTATION_FINITE_SUPPORT = Miz3_inline.prove
 (`!p. permutation p ==> FINITE {x:A | ~(p x = x)}`,
  ("@binding:Library/permutations.ml:892:4:PERMUTATION_FINITE_SUPPORT:0", {miz|!(p:A->A). (permutation p ==> FINITE {x | ~(p x = x)})
proof
  forall a b (p :A->A).
      FINITE {x | ~((p :A->A) x = x)} /\ ~(a = b)
      ==> FINITE {x | ~((swap (a,b) o (p :A->A)) x = x)} [sufficient4]
  proof
    let a b be A;
    let p be A->A;
    assume FINITE {x | ~(p x = x)} /\ ~(a = b) [hyp];
    exists t. FINITE t /\ {x | ~((swap (a,b) o p) x = x)} SUBSET t [sufficient5]
    proof
      take a INSERT b INSERT {x | ~(p x = x)};
      forall x. ~((swap (a,b) o p) x = x) ==> x = a \/ x = b \/ ~(p x = x) [sufficient6] by (REWRITE_TAC [o_THM; swap] THEN MESON_TAC []), hyp;
    qed by ASM_REWRITE_TAC [FINITE_INSERT; SUBSET; IN_INSERT; IN_ELIM_THM], hyp, sufficient6;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient5;
  FINITE {(x :A) | ~(I (x :A) = (x :A))} /\
  (forall a b p (n :num).
       FINITE {(x :A) | ~(p (x :A) = (x :A))} /\ ~(a = b)
       ==> FINITE {(x :A) | ~((swap (a,b) o p) (x :A) = (x :A))}) [sufficient3] by REWRITE_TAC [I_THM; FINITE_RULES; SET_RULE `{x | F} = {}`], sufficient4;
  forall n (p :A->A).
      swapseq n (p :A->A) ==> FINITE {x | ~((p :A->A) x = x)} [sufficient2] by MATCH_MP_TAC swapseq_INDUCT, sufficient3;
  (!(p :A->A). forall n. swapseq n p ==> FINITE {x | ~(p x = x)}) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [permutation; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let PERMUTATION_LEMMA = Miz3_inline.prove
 (`!s p:A->A.
       FINITE s /\
       (!y. ?!x. p(x) = y) /\ (!x. ~(x IN s) ==> p x = x)
       ==> permutation p`,
  ("@binding:Library/permutations.ml:903:4:PERMUTATION_LEMMA:0", {miz|(!(s :A->bool).
 !p.
     FINITE s /\ (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
     ==> permutation p) [1]
proof
  (!(p :A->A). (!x. p x = x) ==> (!y. ?!x. p x = y) ==> permutation p) [2]
  proof
    let p be A->A;
    assume !x. p x = x [3];
    assume !y. ?!x. p x = y [4];
    p = I [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FUN_EQ_THM; I_THM]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "p:A->A = I")
  (fun th -> REWRITE_TAC [th; PERMUTATION_I])),4,3,5;
  (!(p :A->A). (!y. ?!x. p x = y) /\ (!x. p x = x) ==> permutation p) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(p :A->A).
   (!y. ?!x. p x = y) /\ (!x. ~(x IN {}) ==> p x = x) ==> permutation p) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY]),6;
  !a s.
      (!(p :A->A).
       (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
       ==> permutation p) /\
      ~(a IN s) /\
      FINITE s
      ==> (!(p :A->A).
           (!y. ?!x. p x = y) /\
           (!x'. ~(x' IN a INSERT s) ==> p x' = x')
           ==> permutation p) [8]
  proof
    let a be A;
    let s be A->bool;
    FINITE s
    ==> ~(a IN s)
    ==> (!p. (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x) ==> permutation p)
    ==> (!p.
    (!y. ?!x. p x = y) /\ (!x'. ~(x' IN a INSERT s) ==> p x' = x')
    ==> permutation p) [9]
    proof
      assume FINITE s [10];
      assume ~(a IN s) [11];
      assume !p.
                 (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
                 ==> permutation p [12];
      !p.
          (!x'. ~(x' = a \/ x' IN s) ==> p x' = x')
          ==> (!y. ?!x. p x = y)
          ==> permutation p [13]
      proof
        let p be A->A;
        assume !x'. ~(x' = a \/ x' IN s) ==> p x' = x' [14];
        assume !y. ?!x. p x = y [15];
        p a = a
        ==> (!y.
                 (?x. p x = y) /\
                 (!x x'. p x = y /\ p x' = y ==> x = x'))
        ==> (!y.
                 (?x.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y) /\
                 (!x x'.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y /\
                      (if p x' = a
                       then p a
                       else if p x' = p a then a else p x') =
                      y
                      ==> x = x')) [16]
        proof
          assume p a = a [17];
          (!y.
               (?x. p x = y) /\ (!x x'. p x = y /\ p x' = y ==> x = x'))
          ==> (!y.
                   (?x.
                        (if p x = a
                         then a
                         else if p x = a then a else p x) =
                        y) /\
                   (!x x'.
                        (if p x = a
                         then a
                         else if p x = a then a else p x) =
                        y /\
                        (if p x' = a
                         then a
                         else if p x' = a then a else p x') =
                        y
                        ==> x = x')) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),11,10,14,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,14,17,18;
        ~(p a = a)
        ==> (!y.
                 (?x. p x = y) /\
                 (!x x'. p x = y /\ p x' = y ==> x = x'))
        ==> (!y.
                 (?x.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y) /\
                 (!x x'.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y /\
                      (if p x' = a
                       then p a
                       else if p x' = p a then a else p x') =
                      y
                      ==> x = x')) [19]
        proof
          assume ~(p a = a) [20];
          (!y.
               (?x. p x = y) /\ (!x x'. p x = y /\ p x' = y ==> x = x'))
          ==> (!y.
                   (?x.
                        p x = a /\ p a = y \/
                        ~(p x = a) /\
                        (p x = p a /\ a = y \/ ~(p x = p a) /\ p x = y)) /\
                   (!x x'.
                        (p x = a /\ p a = y \/
                         ~(p x = a) /\
                         (p x = p a /\ a = y \/
                          ~(p x = p a) /\ p x = y)) /\
                        (p x' = a /\ p a = y \/
                         ~(p x' = a) /\
                         (p x' = p a /\ a = y \/
                          ~(p x' = p a) /\ p x' = y))
                        ==> x = x')) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),11,10,14,20;
          (!y.
               (?x. p x = y) /\ (!x x'. p x = y /\ p x' = y ==> x = x'))
          ==> (!y.
                   (?x.
                        if p x = a
                        then p a = y
                        else if p x = p a then a = y else p x = y) /\
                   (!x x'.
                        (if p x = a
                         then p a = y
                         else if p x = p a then a = y else p x = y) /\
                        (if p x' = a
                         then p a = y
                         else if p x' = p a then a = y else p x' = y)
                        ==> x = x')) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(if p then x else y) <=> p /\\ x \\/ ~p /\\ y")]),11,10,14,20,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT
     (parse_term "(if p then x else y) = a <=> if p then x = a else y = a")]),11,10,14,20,22;
        (!y. (?x. p x = y) /\ (!x x'. p x = y /\ p x' = y ==> x = x'))
        ==> (!y.
                 (?x.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y) /\
                 (!x x'.
                      (if p x = a
                       then p a
                       else if p x = p a then a else p x) =
                      y /\
                      (if p x' = a
                       then p a
                       else if p x' = p a then a else p x') =
                      y
                      ==> x = x')) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:A->A) a = a")),11,10,14,16,19;
        (!y. ?!x. p x = y) ==> (!y. ?!x. (swap (a,p a) o p) x = y) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; swap; o_THM]),11,10,14,23;
        !y. ?!x. (swap (a,p a) o p) x = y [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!y. ?!x. (p:A->A) x = y")),11,10,15,14,24;
        p a = a
        ==> (!x.
                 ~(x IN s)
                 ==> (if p x = a
                      then p a
                      else if p x = p a then a else p x) =
                     x) [26]
        proof
          assume p a = a [27];
          !x.
              ~(x IN s)
              ==> (if p x = a then a else if p x = a then a else p x) =
                  x [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),11,10,15,14,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,15,14,27,28;
        ~(p a = a)
        ==> (!x.
                 ~(x IN s)
                 ==> (if p x = a
                      then p a
                      else if p x = p a then a else p x) =
                     x) [29]
        proof
          assume ~(p a = a) [30];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),11,10,15,14,30;
        !x.
            ~(x IN s)
            ==> (if p x = a then p a else if p x = p a then a else p x) =
                x [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:A->A) a = a")),11,10,15,14,26,29;
        !x. ~(x IN s) ==> (swap (a,p a) o p) x = x [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [swap; o_THM]),11,10,15,14,31;
        (!y. ?!x. (swap (a,p a) o p) x = y) /\
        (!x. ~(x IN s) ==> (swap (a,p a) o p) x = x) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),11,10,15,14,25,32;
        permutation (swap (a,p a) o p) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),12,11,10,15,14,33;
        permutation (swap (a,p a)) /\ permutation (swap (a,p a) o p) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PERMUTATION_SWAP]),12,11,10,15,14,34;
        permutation (swap (a,p a) o swap (a,p a) o p) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PERMUTATION_COMPOSE),12,11,10,15,14,35;
        permutation ((swap (a,p a) o swap (a,p a)) o p) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM o_ASSOC]),12,11,10,15,14,36;
        permutation ((swap (a,p a) o swap (a,p a)) o p)
        ==> permutation p [38]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [SWAP_IDEMPOTENT; I_O_ID]),12,11,10,15,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "permutation((swap(a,p(a)) o swap(a,p(a))) o (p:A->A))") MP_TAC),12,11,10,15,14,37,38;
      !p.
          (!y. ?!x. p x = y) /\
          (!x'. ~(x' = a \/ x' IN s) ==> p x' = x')
          ==> permutation p [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),12,11,10,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),12,11,10,39;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),9;
  !x s.
      (!(p :A->A).
       (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
       ==> permutation p) /\
      ~(x IN s) /\
      FINITE s
      ==> (!(p :A->A).
           (!y. ?!x. p x = y) /\
           (!x'. ~(x' IN x INSERT s) ==> p x' = x')
           ==> permutation p) [40]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),8;
  (!(p :A->A).
   (!y. ?!x. p x = y) /\ (!x. ~(x IN {}) ==> p x = x) ==> permutation p) /\
  (!x s.
       (!(p :A->A).
        (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
        ==> permutation p) /\
       ~(x IN s) /\
       FINITE s
       ==> (!(p :A->A).
            (!y. ?!x. p x = y) /\
            (!x'. ~(x' IN x INSERT s) ==> p x' = x')
            ==> permutation p)) [41]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,40;
  (!(s :A->bool).
   FINITE s
   ==> (!p.
            (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
            ==> permutation p)) [42]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),41;
  (!(s :A->bool).
   !p.
       FINITE s
       ==> (!y. ?!x. p x = y) /\ (!x. ~(x IN s) ==> p x = x)
       ==> permutation p) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),42;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),43;
|miz}));;

let PERMUTATION = Miz3_inline.prove
 (`!p. permutation p <=> (!y. ?!x. p(x) = y) /\ FINITE {x:A | ~(p(x) = x)}`,
  ("@binding:Library/permutations.ml:933:4:PERMUTATION:0", {miz|!(p:A->A). (permutation p <=>
(forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)})
proof
  let p be A->A;
  permutation p
  ==> (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)} [forward] by SIMP_TAC [PERMUTATION_BIJECTIVE; PERMUTATION_FINITE_SUPPORT];
  (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)}
  ==> permutation p [backward]
  proof
    assume (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)} [hyp];
    exists s.
        FINITE s /\
        (forall y. existsunique x. p x = y) /\
        (forall x. ~(x IN s) ==> p x = x) [sufficient]
    proof
      take {x | ~(p x = x)};
    qed by ASM_SIMP_TAC [IN_ELIM_THM], hyp;
  qed by MATCH_MP_TAC PERMUTATION_LEMMA, sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let PERMUTATION_INVERSE_WORKS = Miz3_inline.prove
 (`!p. permutation p ==> inverse p o p = I /\ p o inverse p = I`,
  ("@binding:Library/permutations.ml:941:4:PERMUTATION_INVERSE_WORKS:0", {miz|!(p:?169208->?169208). (permutation p ==> inverse p o p = I /\ p o inverse p = I) by MESON_TAC [PERMUTATION_BIJECTIVE; SURJECTIVE_INVERSE_o; INJECTIVE_INVERSE_o];
|miz}));;

let PERMUTATION_INVERSE_COMPOSE = Miz3_inline.prove
 (`!p q. permutation p /\ permutation q
         ==> inverse(p o q) = inverse q o inverse p`,
  ("@binding:Library/permutations.ml:946:4:PERMUTATION_INVERSE_COMPOSE:0", {miz|!(p:?169247->?169247) q. (permutation p /\ permutation q
==> inverse (p o q) = inverse q o inverse p)
proof
  let p q be ?169247->?169247;
  assume permutation p /\ permutation q [hyp];
  permutation p [part] by MESON_TAC, hyp;
  permutation q [part2] by MESON_TAC, hyp;
  now [first]
    assume inverse p o p = I [hyp2];
    assume p o inverse p = I [hyp3];
    assume inverse q o q = I [hyp4];
    assume q o inverse q = I [hyp5];
    thus p o q o inverse q o inverse p = I by (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [o_ASSOC] THEN ASM_REWRITE_TAC [I_O_ID]), hyp2, hyp3, hyp4, hyp5;
  end;
  now [second]
    assume inverse p o p = I [hyp6];
    assume p o inverse p = I [hyp7];
    assume inverse q o q = I [hyp8];
    assume q o inverse q = I [hyp9];
    thus inverse q o inverse p o p o q = I by (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [o_ASSOC] THEN ASM_REWRITE_TAC [I_O_ID]), hyp6, hyp7, hyp8, hyp9;
  end;
  inverse p o p = I /\ p o inverse p = I
  ==> inverse q o q = I /\ q o inverse q = I
  ==> p o q o inverse q o inverse p = I /\
      inverse q o inverse p o p o q = I [sufficient3] by REPEAT STRIP_TAC, first, second;
  inverse p o p = I /\ p o inverse p = I
  ==> inverse q o q = I /\ q o inverse q = I
  ==> (p o q) o inverse q o inverse p = I /\
      (inverse q o inverse p) o p o q = I [sufficient2] by REWRITE_TAC [GSYM o_ASSOC], sufficient3;
  (p o q) o inverse q o inverse p = I /\
  (inverse q o inverse p) o p o q = I [sufficient] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PERMUTATION_INVERSE_WORKS))), part, part2, sufficient2;
qed by MATCH_MP_TAC INVERSE_UNIQUE_o, sufficient;
|miz}));;

let PERMUTATION_COMPOSE_EQ = Miz3_inline.prove
 (`(!p q:A->A. permutation(p) ==> (permutation(p o q) <=> permutation q)) /\
   (!p q:A->A. permutation(q) ==> (permutation(p o q) <=> permutation p))`,
  ("@binding:Library/permutations.ml:955:4:PERMUTATION_COMPOSE_EQ:0", {miz|(!(p :A->A).
 forall q. permutation p ==> (permutation (p o q) <=> permutation q)) /\
(!(p :A->A).
 forall q. permutation q ==> (permutation (p o q) <=> permutation p))
proof
  now [first]
    let p q be A->A;
    assume permutation p [hyp];
    thus permutation (p o q) <=> permutation q
    proof
      permutation (inverse p) [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PERMUTATION_INVERSE)) THEN FIRST_ASSUM ACCEPT_TAC), hyp;
      permutation (p o q) ==> permutation q [forward]
      proof
        permutation (inverse p o p o q) ==> permutation q [sufficient2] by (ASM_SIMP_TAC [o_ASSOC; PERMUTATION_INVERSE_WORKS] THEN REWRITE_TAC [I_O_ID]), hyp, fact;
        (permutation (inverse p) ==> permutation (inverse p o p o q))
        ==> permutation q [sufficient] by ASM_SIMP_TAC [GSYM o_ASSOC; PERMUTATION_INVERSE_WORKS], hyp, fact, sufficient2;
      qed by DISCH_THEN
        ((o) ((o) MP_TAC (SPEC `inverse(p:A->A)`))
           (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PERMUTATION_COMPOSE))), hyp, fact, sufficient;
      permutation q ==> permutation (p o q) [backward] by ASM_SIMP_TAC [PERMUTATION_COMPOSE], hyp;
    qed by EQ_TAC, forward, backward;
  end;
  now [second]
    let q p be A->A;
    assume permutation q [hyp2];
    thus permutation (p o q) <=> permutation p
    proof
      permutation (inverse q) [fact2] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PERMUTATION_INVERSE)) THEN FIRST_ASSUM ACCEPT_TAC), hyp2;
      permutation (p o q) ==> permutation p [forward2]
      proof
        permutation (p o I) ==> permutation p [sufficient4] by REWRITE_TAC [I_O_ID];
        (permutation (inverse q) ==> permutation ((p o q) o inverse q))
        ==> permutation p [sufficient3] by ASM_SIMP_TAC [GSYM o_ASSOC; PERMUTATION_INVERSE_WORKS], hyp2, fact2, sufficient4;
      qed by DISCH_THEN
        ((o) ((o) MP_TAC (SPEC `inverse(q:A->A)`))
           (MATCH_MP (REWRITE_RULE [IMP_CONJ] PERMUTATION_COMPOSE))), hyp2, fact2, sufficient3;
      permutation p ==> permutation (p o q) [backward2] by ASM_SIMP_TAC [PERMUTATION_COMPOSE], hyp2;
    qed by EQ_TAC, forward2, backward2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let PERMUTATION_COMPOSE_SWAP = Miz3_inline.prove
 (`(!p a b:A. permutation(swap(a,b) o p) <=> permutation p) /\
   (!p a b:A. permutation(p o swap(a,b)) <=> permutation p)`,
  ("@binding:Library/permutations.ml:969:4:PERMUTATION_COMPOSE_SWAP:0", {miz|(forall p (a :A) b.
     permutation (swap ((a :A),b) o p) <=> permutation p) /\
(forall p (a :A) b.
     permutation (p o swap ((a :A),b)) <=> permutation p) by SIMP_TAC [PERMUTATION_COMPOSE_EQ; PERMUTATION_SWAP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relation to "permutes".                                                   *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION_PERMUTES = Miz3_inline.prove
 (`!p:A->A. permutation p <=> ?s. FINITE s /\ p permutes s`,
  ("@binding:Library/permutations.ml:978:4:PERMUTATION_PERMUTES:0", {miz|!(p:A->A). (permutation p <=> (exists s. FINITE s /\ p permutes s))
proof
  let p be A->A;
  now [forward]
    assume (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)} [hyp];
    thus exists s.
        FINITE s /\
        (forall x. ~(x IN s) ==> p x = x) /\
        (forall y. existsunique x. p x = y)
    proof
      exists s. FINITE s /\ (forall x. ~(x IN s) ==> p x = x) [sufficient2]
      proof
        take {x | ~(p x = x)};
      qed by ASM_SIMP_TAC [IN_ELIM_THM], hyp;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  end;
  (exists s.
       FINITE s /\
       (forall x. ~(x IN s) ==> p x = x) /\
       (forall y. existsunique x. p x = y))
  ==> (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)} [backward]
  proof
    now [sufficient3]
      let s be A->bool;
      assume FINITE s [hyp2];
      assume forall x. ~(x IN s) ==> p x = x [hyp3];
      assume forall y. existsunique x. p x = y [hyp4];
      thus (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)}
      proof
        exists t. FINITE t /\ {x | ~(p x = x)} SUBSET t [sufficient5]
        proof
          take s;
        qed by (ASM_SIMP_TAC [IN_ELIM_THM; SUBSET] THEN ASM_MESON_TAC []), hyp2, hyp3, hyp4;
        FINITE {x | ~(p x = x)} [sufficient4] by MATCH_MP_TAC FINITE_SUBSET, sufficient5;
      qed by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, sufficient4;
    end;
  qed by STRIP_TAC, sufficient3;
  (forall y. existsunique x. p x = y) /\ FINITE {x | ~(p x = x)} <=>
  (exists s.
       FINITE s /\
       (forall x. ~(x IN s) ==> p x = x) /\
       (forall y. existsunique x. p x = y)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [PERMUTATION; permutes], sufficient;
|miz}));;

let PERMUTATION_RESTRICT = Miz3_inline.prove
 (`!Q (p:A->A).
        permutation p /\ (!x. Q(p x) <=> Q x)
        ==> permutation (\i. if Q i then p i else i)`,
  ("@binding:Library/permutations.ml:986:4:PERMUTATION_RESTRICT:0", {miz|!(Q:A->bool) p. (permutation p /\ (forall x. Q (p x) <=> Q x)
==> permutation (\i. if Q i then p i else i))
proof
  let Q be A->bool;
  let p be A->A;
  (forall x. Q (p x) <=> Q x)
  ==> permutation p
  ==> permutation (\i. if Q i then p i else i) [sufficient]
  proof
    assume forall x. Q (p x) <=> Q x [hyp];
    forall s.
        FINITE s /\ p permutes s
        ==> FINITE s /\ (\i. if Q i then p i else i) permutes s [sufficient3] by ASM_MESON_TAC [PERMUTES_RESTRICT], hyp;
    (exists s. FINITE s /\ p permutes s)
    ==> (exists s. FINITE s /\ (\i. if Q i then p i else i) permutes s) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
  qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient2;
qed by REWRITE_TAC [IMP_CONJ_ALT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence a sort of induction principle composing by swaps.                   *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_INDUCT = Miz3_inline.prove
 (`!P s. FINITE s /\
         P I /\
         (!a b:A p. a IN s /\ b IN s /\ P p /\ permutation p
                    ==> P (swap(a,b) o p))
         ==> (!p. p permutes s ==> P p)`,
  ("@binding:Library/permutations.ml:998:4:PERMUTES_INDUCT:0", {miz|!(P:(A->A)->bool) s. (FINITE s /\
P I /\
(forall a b p.
     a IN s /\ b IN s /\ P p /\ permutation p ==> P (swap (a,b) o p))
==> (forall p. p permutes s ==> P p))
proof
  (!(P :(A->A)->bool).
   P I
   ==> (forall s.
            FINITE s
            ==> (forall a b p.
                     a IN s /\ b IN s /\ P p /\ permutation p
                     ==> P (swap (a,b) o p))
            ==> (forall p. p permutes s ==> P p))) [sufficient2]
  proof
    let P be (A->A)->bool;
    assume P I [hyp];
    now [first]
      let p be A->A;
      assume p = I [hyp3];
      thus P p by ASM_REWRITE_TAC [], hyp, hyp3;
    end;
    now [second]
      let x be A;
      let s be A->bool;
      let p be A->A;
      assume (forall a b p.
           a IN s /\ b IN s /\ P p /\ permutation p ==> P (swap (a,b) o p))
      ==> (forall p. p permutes s ==> P p) [hyp4];
      assume ~(x IN s) [hyp5];
      assume FINITE s [hyp6];
      assume forall a b p.
          (a = x \/ a IN s) /\ (b = x \/ b IN s) /\ P p /\ permutation p
          ==> P (swap (a,b) o p) [hyp7];
      assume p permutes x INSERT s [hyp8];
      thus P p
      proof
        p = swap (x,p x) o swap (x,p x) o p [first2] by REWRITE_TAC [o_ASSOC; SWAP_IDEMPOTENT; I_O_ID];
        P (swap (x,p x) o swap (x,p x) o p) [second2]
        proof
          forall a b p.
              a IN s /\ b IN s /\ P p /\ permutation p ==> P (swap (a,b) o p) [first3] by ASM_MESON_TAC [], hyp, hyp5, hyp6, hyp7, hyp8;
          (forall p. p permutes s ==> P p)
          ==> P (swap (x,p x) o swap (x,p x) o p) [second3]
          proof
            now [sufficient6]
              assume forall p. p permutes s ==> P p [hyp9];
              thus (x = x \/ x IN s) /\
              (p x = x \/ p x IN s) /\
              P (swap (x,p x) o p) /\
              permutation (swap (x,p x) o p) by ASM_MESON_TAC
                [PERMUTES_IN_IMAGE;
                IN_INSERT;
                PERMUTES_INSERT_LEMMA;
                PERMUTATION_PERMUTES;
                FINITE_INSERT;
                PERMUTATION_COMPOSE;
                PERMUTATION_SWAP], hyp, hyp5, hyp6, hyp8, hyp9;
            end;
          qed by DISCH_THEN (fun th -> then_ (FIRST_X_ASSUM MATCH_MP_TAC) (ASSUME_TAC th)), hyp, hyp5, hyp6, hyp7, hyp8, sufficient6;
          ((forall a b p.
                a IN s /\ b IN s /\ P p /\ permutation p ==> P (swap (a,b) o p))
           ==> (forall p. p permutes s ==> P p))
          ==> P (swap (x,p x) o swap (x,p x) o p) [sufficient5] by ANTS_TAC, hyp, hyp5, hyp6, hyp7, hyp8, first3, second3;
        qed by MATCH_MP_TAC, sufficient5, hyp4;
      qed by SUBGOAL_THEN `p = swap(x,p x) o swap(x,p x) o (p:A->A)`
        SUBST1_TAC, hyp, hyp4, hyp5, hyp6, hyp7, hyp8, first2, second2;
    end;
    ((forall a b p.
          a IN {} /\ b IN {} /\ P p /\ permutation p ==> P (swap (a,b) o p))
     ==> (forall p. p = I ==> P p)) /\
    (forall x s.
         ((forall a b p.
               a IN s /\ b IN s /\ P p /\ permutation p
               ==> P (swap (a,b) o p))
          ==> (forall p. p permutes s ==> P p)) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall a b p.
                  (a = x \/ a IN s) /\
                  (b = x \/ b IN s) /\
                  P p /\
                  permutation p
                  ==> P (swap (a,b) o p))
         ==> (forall p. p permutes x INSERT s ==> P p)) [sufficient4] by REPEAT STRIP_TAC, hyp, first, second;
    ((forall a b p.
          a IN {} /\ b IN {} /\ P p /\ permutation p ==> P (swap (a,b) o p))
     ==> (forall p. p permutes {} ==> P p)) /\
    (forall x s.
         ((forall a b p.
               a IN s /\ b IN s /\ P p /\ permutation p
               ==> P (swap (a,b) o p))
          ==> (forall p. p permutes s ==> P p)) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall a b p.
                  a IN x INSERT s /\
                  b IN x INSERT s /\
                  P p /\
                  permutation p
                  ==> P (swap (a,b) o p))
         ==> (forall p. p permutes x INSERT s ==> P p)) [sufficient3] by ASM_REWRITE_TAC [PERMUTES_EMPTY; IN_INSERT], hyp, sufficient4;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
  (!(P :(A->A)->bool).
   forall s.
       P I
       ==> FINITE s
       ==> (forall a b p.
                a IN s /\ b IN s /\ P p /\ permutation p
                ==> P (swap (a,b) o p))
       ==> (forall p. p permutes s ==> P p)) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC
  [TAUT `a /\ b /\ c ==> d <=> b ==> a ==> c ==> d`], sufficient;
|miz}));;

let PERMUTES_INDUCT_STRONG = Miz3_inline.prove
 (`!P s:A->bool.
        FINITE s /\
        P I /\
        (!a b p. a IN s /\ b IN s /\ ~(a = b) /\ P p /\ p permutes s
                 ==> P (swap(a,b) o p))
        ==> !p. p permutes s ==> P p`,
  ("@binding:Library/permutations.ml:1018:4:PERMUTES_INDUCT_STRONG:0", {miz|!P (s :A->bool).
    FINITE (s :A->bool) /\
    P I /\
    (!a b p.
         a IN (s :A->bool) /\
         b IN (s :A->bool) /\
         ~(a = b) /\
         P p /\
         p permutes (s :A->bool)
         ==> P (swap (a,b) o p))
    ==> (!p. p permutes (s :A->bool) ==> P p) [1]
proof
  (!(s :A->bool).
   !P.
       FINITE s /\
       P I /\
       (!a b p.
            a IN s /\ b IN s /\ ~(a = b) /\ P p /\ p permutes s
            ==> P (swap (a,b) o p))
       ==> (!p. p permutes s ==> P p)) [2]
  proof
    let s be A->bool;
    let P be (A->A)->bool;
    (!a b p.
    a IN s /\ b IN s /\ ~(a = b) /\ P p /\ p permutes s
    ==> P (swap (a,b) o p))
    ==> P I
    ==> FINITE s
    ==> (!p. p permutes s ==> P p) [3]
    proof
      assume !a b p.
                 a IN s /\ b IN s /\ ~(a = b) /\ P p /\ p permutes s
                 ==> P (swap (a,b) o p) [4];
      assume P I [5];
      assume FINITE s [6];
      !a b p.
          a IN s /\ b IN s /\ (p permutes s /\ P p) /\ permutation p
          ==> P (swap (a,b) o p) [7]
      proof
        let a b be A;
        a = b
        ==> (!p.
                 a IN s /\
                 b IN s /\
                 (p permutes s /\ P p) /\
                 permutation p
                 ==> P (swap (a,b) o p)) [8]
        proof
          assume a = b [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SWAP_REFL; I_O_ID]),6,5,4,9;
        ~(a = b)
        ==> (!p.
                 a IN s /\
                 b IN s /\
                 (p permutes s /\ P p) /\
                 permutation p
                 ==> P (swap (a,b) o p)) [10]
        proof
          assume ~(a = b) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SWAP_REFL; I_O_ID]),6,5,4,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:A = b")),6,5,4,8,10;
      FINITE s /\
      (I permutes s /\ P I) /\
      (!a b p.
           a IN s /\ b IN s /\ (p permutes s /\ P p) /\ permutation p
           ==> swap (a,b) o p permutes s /\ P (swap (a,b) o p)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PERMUTES_I; PERMUTES_COMPOSE; PERMUTES_SWAP]),6,5,4,7;
      !p. p permutes s ==> p permutes s /\ P p [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PERMUTES_INDUCT),6,5,4,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q <=> p ==> p /\\ q")]),6,5,4,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sign of a permutation as a real number.                                   *)
(* ------------------------------------------------------------------------- *)

let sign = new_definition
 `(sign p):real = if evenperm p then &1 else -- &1`;;

let SIGN_NZ = Miz3_inline.prove
 (`!p. ~(sign p = &0)`,
  ("@binding:Library/permutations.ml:1039:4:SIGN_NZ:0", {miz|!(p:?169671->?169671). (~(sign p = &0)) by (REWRITE_TAC [sign] THEN REAL_ARITH_TAC);
|miz}));;

let SIGN_I = Miz3_inline.prove
 (`sign I = &1`,
  ("@binding:Library/permutations.ml:1043:4:SIGN_I:0", {miz|(sign :(?169680->?169680)->real) I = &1 by REWRITE_TAC [sign; EVENPERM_I];
|miz}));;

let SIGN_ID = Miz3_inline.prove
 (`sign(\x:A. x) = &1`,
  ("@binding:Library/permutations.ml:1047:4:SIGN_ID:0", {miz|sign (\(x :A). x) = &1 by REWRITE_TAC [sign; EVENPERM_ID];
|miz}));;

let SIGN_INVERSE = Miz3_inline.prove
 (`!p. permutation p ==> sign(inverse p) = sign p`,
  ("@binding:Library/permutations.ml:1051:4:SIGN_INVERSE:0", {miz|!(p:?169701->?169701). (permutation p ==> sign (inverse p) = sign p) by SIMP_TAC [sign; EVENPERM_INVERSE];
|miz}));;

let SIGN_COMPOSE = Miz3_inline.prove
 (`!p q. permutation p /\ permutation q ==> sign(p o q) = sign(p) * sign(q)`,
  ("@binding:Library/permutations.ml:1055:4:SIGN_COMPOSE:0", {miz|!(p:?169728->?169728) q. (permutation p /\ permutation q ==> sign (p o q) = sign p * sign q) by (SIMP_TAC [sign; EVENPERM_COMPOSE] THEN REAL_ARITH_TAC);
|miz}));;

let SIGN_SWAP = Miz3_inline.prove
 (`!a b. sign(swap(a,b)) = if a = b then &1 else -- &1`,
  ("@binding:Library/permutations.ml:1059:4:SIGN_SWAP:0", {miz|!(a:?169770) b. (sign (swap (a,b)) = (if a = b then &1 else -- &1)) by REWRITE_TAC [sign; EVENPERM_SWAP];
|miz}));;

let SIGN_IDEMPOTENT = Miz3_inline.prove
 (`!p. sign(p) * sign(p) = &1`,
  ("@binding:Library/permutations.ml:1063:4:SIGN_IDEMPOTENT:0", {miz|(!(p :?169791->?169791). real_mul (sign p) (sign p) = (real_of_num 1)) [1]
proof
  let p be ?169791->?169791;
  evenperm p
  ==> real_mul (real_of_num 1) (real_of_num 1) = (real_of_num 1) [2]
  proof
    assume evenperm p [3];
  qed by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),3;
  ~evenperm p
  ==> real_mul (real_neg (real_of_num 1)) (real_neg (real_of_num 1)) =
      (real_of_num 1) [4]
  proof
    assume ~evenperm p [5];
  qed by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),5;
  real_mul
  (if evenperm p then (real_of_num 1) else real_neg (real_of_num 1))
  (if evenperm p then (real_of_num 1) else real_neg (real_of_num 1)) =
  (real_of_num 1) [6] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sign]),6;
|miz}));;

let REAL_ABS_SIGN = Miz3_inline.prove
 (`!p. abs(sign p) = &1`,
  ("@binding:Library/permutations.ml:1068:4:REAL_ABS_SIGN:0", {miz|!(p:?169807->?169807). (abs (sign p) = &1) by (REWRITE_TAC [sign] THEN REAL_ARITH_TAC);
|miz}));;

let REAL_SGN_SIGN = Miz3_inline.prove
 (`!p:A->A. real_sgn(sign p) = sign p`,
  ("@binding:Library/permutations.ml:1072:4:REAL_SGN_SIGN:0", {miz|(!(p :A->A). real_sgn (sign p) = sign p) [1]
proof
  let p be A->A;
  evenperm p ==> real_sgn (real_of_num 1) = (real_of_num 1) [2]
  proof
    assume evenperm p [3];
    real_gt (real_of_num 1) (real_of_num 0) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_SGN_EQ]),3,4;
  ~evenperm p
  ==> real_sgn (real_neg (real_of_num 1)) = real_neg (real_of_num 1) [5]
  proof
    assume ~evenperm p [6];
    real_lt (real_neg (real_of_num 1)) (real_of_num 0) [7]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_SGN_EQ]),6,7;
  real_sgn
  (if evenperm p then (real_of_num 1) else real_neg (real_of_num 1)) =
  (if evenperm p then (real_of_num 1) else real_neg (real_of_num 1)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sign]),8;
|miz}));;

let EVENPERM_TRANSFER = Miz3_inline.prove
 (`!(f:A->B) s p q.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        p permutes s /\
        (!x. x IN s ==> q(f x) = f(p x)) /\
        (!y. ~(y IN IMAGE f s) ==> q y = y)
        ==> (evenperm q <=> evenperm p)`,
  ("@binding:Library/permutations.ml:1078:4:EVENPERM_TRANSFER:0", {miz|(!(f :A->B).
 !s p q.
     FINITE s /\
     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
     p permutes s /\
     (!x. x IN s ==> q (f x) = f (p x)) /\
     (!y. ~(y IN IMAGE f s) ==> q y = y)
     ==> evenperm q = evenperm p) [1]
proof
  let f be A->B;
  !s p q.
      FINITE s /\
      (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
      p permutes s /\
      (!x. x IN s ==> q (f x) = f (p x)) /\
      (!y. ~(y IN IMAGE f s) ==> q y = y)
      ==> evenperm q = evenperm p [2]
  proof
    let s be A->bool;
    (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    ==> FINITE s
    ==> (!p q.
    p permutes s /\
    (!x. x IN s ==> q (f x) = f (p x)) /\
    (!y. ~(y IN IMAGE f s) ==> q y = y)
    ==> evenperm q = evenperm p) [3]
    proof
      assume !x y. x IN s /\ y IN s /\ f x = f y ==> x = y [4];
      assume FINITE s [5];
      !g.
          (!x. x IN s ==> g (f x) = x)
          ==> (!p q.
                   p permutes s /\
                   (!x. x IN s ==> q (f x) = f (p x)) /\
                   (!y. ~(y IN IMAGE f s) ==> q y = y)
                   ==> evenperm q = evenperm p) [6]
      proof
        let g be B->A;
        assume !x. x IN s ==> g (f x) = x [7];
        !p q.
            ((!x. x IN s ==> q (f x) = f (p x)) /\
             (!y. ~(y IN IMAGE f s) ==> q y = y)) =
            (!x. q x = (if x IN IMAGE f s then f (p (g x)) else x)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,7;
        !p q.
            ((!x. x IN s ==> q (f x) = f (p x)) /\
             (!y. ~(y IN IMAGE f s) ==> q y = y)) =
            q =
            (\x. if x IN IMAGE f s then f (p (g x)) else x) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,7,8;
        !x. (if x IN IMAGE f s then f (g x) else x) = x [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,7;
        (\x. if x IN IMAGE f s then f (g x) else x) = I [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; I_THM]),5,7,10;
        !a b p.
            a IN s /\
            b IN s /\
            ~(a = b) /\
            evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) =
            evenperm p /\
            p permutes s
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (a,b) o p) [12]
        proof
          let a b be A;
          let p be A->A;
          p permutes s
          ==> evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) =
              evenperm p
          ==> ~(a = b)
          ==> b IN s
          ==> a IN s
          ==> evenperm
              (\x.
                   if x IN IMAGE f s
                   then f (swap (a,b) (p (g x)))
                   else x) =
              evenperm (swap (a,b) o p) [13]
          proof
            assume p permutes s [14];
            assume evenperm
                   (\x. if x IN IMAGE f s then f (p (g x)) else x) =
                   evenperm p [15];
            assume ~(a = b) [16];
            assume b IN s [17];
            assume a IN s [18];
            ?s. FINITE s /\ p permutes s [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,7,18,17,16,15,14;
            (a = b) = f a = f b [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,7,18,17,16,14;
            evenperm (swap (a,b)) = evenperm (swap (f a,f b)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVENPERM_SWAP]),5,7,18,17,16,14,20;
            p permutes s /\
            (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
            (!x.
                 x IN s
                 ==> (\x. if x IN IMAGE f s then f (p (g x)) else x)
                     (f x) =
                     f (p x)) /\
            (!y.
                 ~(y IN IMAGE f s)
                 ==> (\x. if x IN IMAGE f s then f (p (g x)) else x) y =
                     y) [22]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC [])),5,7,18,17,16,14;
            ?p'.
                p' permutes s /\
                (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
                (!x.
                     x IN s
                     ==> (\x.
                              if x IN IMAGE f s then f (p (g x)) else x)
                         (f x) =
                         f (p' x)) /\
                (!y.
                     ~(y IN IMAGE f s)
                     ==> (\x.
                              if x IN IMAGE f s then f (p (g x)) else x)
                         y =
                         y) [23]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A->A"))),5,7,18,17,16,14,22;
            (\x. if x IN IMAGE f s then f (p (g x)) else x) permutes
            IMAGE f s [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PERMUTES_TRANSFER),5,7,18,17,16,14,23;
            FINITE (IMAGE f s) /\
            (\x. if x IN IMAGE f s then f (p (g x)) else x) permutes
            IMAGE f s [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE]),5,7,18,17,16,14,24;
            ?s'.
                FINITE s' /\
                (\x. if x IN IMAGE f s then f (p (g x)) else x) permutes
                s' [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (f:A->B) s")),5,7,18,17,16,14,25;
            permutation (\x. if x IN IMAGE f s then f (p (g x)) else x) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PERMUTATION_PERMUTES]),5,7,18,17,16,14,26;
            (!x. x IN s ==> p x IN s) /\
            (!x. ~(x IN s) ==> p x = x) /\
            (!y. y IN s ==> (?!x. x IN s /\ p x = y))
            ==> (!x.
                     (if x IN IMAGE f s
                      then f
                           (if p (g x) = a
                            then b
                            else if p (g x) = b then a else p (g x))
                      else x) =
                     (if (if x IN IMAGE f s then f (p (g x)) else x) =
                         f a
                      then f b
                      else if (if x IN IMAGE f s
                               then f (p (g x))
                               else x) =
                              f b
                           then f a
                           else if x IN IMAGE f s
                                then f (p (g x))
                                else x)) [28]
            proof
              assume (!x. x IN s ==> p x IN s) /\
                     (!x. ~(x IN s) ==> p x = x) /\
                     (!y. y IN s ==> (?!x. x IN s /\ p x = y)) [29];
              !y.
                  (if y IN IMAGE f s
                   then f
                        (if p (g y) = a
                         then b
                         else if p (g y) = b then a else p (g y))
                   else y) =
                  (if (if y IN IMAGE f s then f (p (g y)) else y) = f a
                   then f b
                   else if (if y IN IMAGE f s then f (p (g y)) else y) =
                           f b
                        then f a
                        else if y IN IMAGE f s then f (p (g y)) else y) [30]
              proof
                let y be B;
                (?x. y = f x /\ x IN s)
                ==> (if ?x. y = f x /\ x IN s
                     then f
                          (if p (g y) = a
                           then b
                           else if p (g y) = b then a else p (g y))
                     else y) =
                    (if (if ?x. y = f x /\ x IN s
                         then f (p (g y))
                         else y) =
                        f a
                     then f b
                     else if (if ?x. y = f x /\ x IN s
                              then f (p (g y))
                              else y) =
                             f b
                          then f a
                          else if ?x. y = f x /\ x IN s
                               then f (p (g y))
                               else y) [31]
                proof
                  assume ?x. y = f x /\ x IN s [32];
                  !x.
                      x IN s
                      ==> f
                          (if p (g (f x)) = a
                           then b
                           else if p (g (f x)) = b
                                then a
                                else p (g (f x))) =
                          (if f (p (g (f x))) = f a
                           then f b
                           else if f (p (g (f x))) = f b
                                then f a
                                else f (p (g (f x)))) [33]
                  proof
                    let x be A;
                    assume x IN s [34];
                    f
                    (if p x = a then b else if p x = b then a else p x) =
                    (if f (p x) = f a
                     then f b
                     else if f (p x) = f b then f a else f (p x)) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,7,18,17,16,29,34;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,7,18,17,16,29,34,35;
                  f
                  (if p (g y) = a
                   then b
                   else if p (g y) = b then a else p (g y)) =
                  (if f (p (g y)) = f a
                   then f b
                   else if f (p (g y)) = f b then f a else f (p (g y))) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "x:A")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),5,7,18,17,16,29,32,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,7,18,17,16,29,32,36;
                ~(?x. y = f x /\ x IN s)
                ==> (if ?x. y = f x /\ x IN s
                     then f
                          (if p (g y) = a
                           then b
                           else if p (g y) = b then a else p (g y))
                     else y) =
                    (if (if ?x. y = f x /\ x IN s
                         then f (p (g y))
                         else y) =
                        f a
                     then f b
                     else if (if ?x. y = f x /\ x IN s
                              then f (p (g y))
                              else y) =
                             f b
                          then f a
                          else if ?x. y = f x /\ x IN s
                               then f (p (g y))
                               else y) [37]
                proof
                  assume ~(?x. y = f x /\ x IN s) [38];
                  y =
                  (if y = f a then f b else if y = f b then f a else y) [39]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,7,18,17,16,29,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,7,18,17,16,29,38,39;
                (if ?x. y = f x /\ x IN s
                 then f
                      (if p (g y) = a
                       then b
                       else if p (g y) = b then a else p (g y))
                 else y) =
                (if (if ?x. y = f x /\ x IN s then f (p (g y)) else y) =
                    f a
                 then f b
                 else if (if ?x. y = f x /\ x IN s
                          then f (p (g y))
                          else y) =
                         f b
                      then f a
                      else if ?x. y = f x /\ x IN s
                           then f (p (g y))
                           else y) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x. y = (f:A->B) x /\\ x IN s")),5,7,18,17,16,29,31,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),5,7,18,17,16,29,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:B")),5,7,18,17,16,29,30;
            !x.
                (if x IN IMAGE f s
                 then f
                      (if p (g x) = a
                       then b
                       else if p (g x) = b then a else p (g x))
                 else x) =
                (if (if x IN IMAGE f s then f (p (g x)) else x) = f a
                 then f b
                 else if (if x IN IMAGE f s then f (p (g x)) else x) =
                         f b
                      then f a
                      else if x IN IMAGE f s then f (p (g x)) else x) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [PERMUTES_ALT])),5,7,18,17,16,14,28;
            (\x.
                 if x IN IMAGE f s then f (swap (a,b) (p (g x))) else x) =
            swap (f a,f b) o
            (\x. if x IN IMAGE f s then f (p (g x)) else x) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_DEF; swap]),5,7,18,17,16,14,41;
            evenperm
            (\x.
                 if x IN IMAGE f s then f (swap (a,b) (p (g x))) else x) =
            evenperm
            (swap (f a,f b) o
             (\x. if x IN IMAGE f s then f (p (g x)) else x)) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,7,18,17,16,14,42;
            evenperm
            (swap (f a,f b) o
             (\x. if x IN IMAGE f s then f (p (g x)) else x)) =
            evenperm (swap (f a,f b)) =
            evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x)
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (f a,f b)) =
                evenperm
                (\x. if x IN IMAGE f s then f (p (g x)) else x) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,7,18,17,16,14,43;
            (permutation
             (\x. if x IN IMAGE f s then f (p (g x)) else x)
             ==> evenperm
                 (swap (f a,f b) o
                  (\x. if x IN IMAGE f s then f (p (g x)) else x)) =
                 evenperm (swap (f a,f b)) =
                 evenperm
                 (\x. if x IN IMAGE f s then f (p (g x)) else x))
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (f a,f b)) =
                evenperm
                (\x. if x IN IMAGE f s then f (p (g x)) else x) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,7,18,17,16,14,27,44;
            (permutation (swap (f a,f b)) /\
             permutation
             (\x. if x IN IMAGE f s then f (p (g x)) else x)
             ==> evenperm
                 (swap (f a,f b) o
                  (\x. if x IN IMAGE f s then f (p (g x)) else x)) =
                 evenperm (swap (f a,f b)) =
                 evenperm
                 (\x. if x IN IMAGE f s then f (p (g x)) else x))
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (f a,f b)) =
                evenperm
                (\x. if x IN IMAGE f s then f (p (g x)) else x) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PERMUTATION_SWAP]),5,7,18,17,16,14,45;
            evenperm
            (\x.
                 if x IN IMAGE f s then f (swap (a,b) (p (g x))) else x) =
            evenperm (swap (f a,f b)) =
            evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) EVENPERM_COMPOSE)) rand)
     snd)),5,7,18,17,16,14,46;
            evenperm
            (\x.
                 if x IN IMAGE f s then f (swap (a,b) (p (g x))) else x) =
            evenperm (swap (a,b)) =
            evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "evenperm(swap(a,b)) = evenperm(swap((f:A->B) a,f b))")
  SUBST1_TAC),5,7,18,17,16,14,21,47;
            evenperm
            (\x.
                 if x IN IMAGE f s then f (swap (a,b) (p (g x))) else x) =
            evenperm (swap (a,b)) =
            evenperm p [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,7,18,17,16,15,14,48;
            evenperm (swap (a,b) o p) =
            evenperm (swap (a,b)) =
            evenperm p
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (a,b) o p) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,7,18,17,16,15,14,49;
            ((?s. FINITE s /\ p permutes s)
             ==> evenperm (swap (a,b) o p) =
                 evenperm (swap (a,b)) =
                 evenperm p)
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (a,b) o p) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,7,18,17,16,15,14,19,50;
            (permutation p
             ==> evenperm (swap (a,b) o p) =
                 evenperm (swap (a,b)) =
                 evenperm p)
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (a,b) o p) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PERMUTATION_PERMUTES]),5,7,18,17,16,15,14,51;
            (permutation (swap (a,b)) /\ permutation p
             ==> evenperm (swap (a,b) o p) =
                 evenperm (swap (a,b)) =
                 evenperm p)
            ==> evenperm
                (\x.
                     if x IN IMAGE f s
                     then f (swap (a,b) (p (g x)))
                     else x) =
                evenperm (swap (a,b) o p) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PERMUTATION_SWAP]),5,7,18,17,16,15,14,52;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) EVENPERM_COMPOSE)) rand)
     snd)),5,7,18,17,16,15,14,53;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,7,13;
        evenperm (I :B->B) = evenperm (I :A->A) /\
        (!a b p.
             a IN s /\
             b IN s /\
             ~(a = b) /\
             evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) =
             evenperm p /\
             p permutes s
             ==> evenperm
                 (\x.
                      if x IN IMAGE f s
                      then f (swap (a,b) (p (g x)))
                      else x) =
                 evenperm (swap (a,b) o p)) [54]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EVENPERM_I]),5,7,12;
        evenperm (\x. if x IN IMAGE f s then f (g x) else x) =
        evenperm (I :A->A) /\
        (!a b p.
             a IN s /\
             b IN s /\
             ~(a = b) /\
             evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) =
             evenperm p /\
             p permutes s
             ==> evenperm
                 (\x.
                      if x IN IMAGE f s
                      then f (swap (a,b) (p (g x)))
                      else x) =
                 evenperm (swap (a,b) o p)) [55] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "(\\x. if x IN IMAGE (f:A->B) s then f (g x) else x) = I")
  SUBST1_TAC),5,7,11,54;
        FINITE s /\
        evenperm
        (\x. if x IN IMAGE f s then f ((I :A->A) (g x)) else x) =
        evenperm (I :A->A) /\
        (!a b p.
             a IN s /\
             b IN s /\
             ~(a = b) /\
             evenperm (\x. if x IN IMAGE f s then f (p (g x)) else x) =
             evenperm p /\
             p permutes s
             ==> evenperm
                 (\x.
                      if x IN IMAGE f s
                      then f ((swap (a,b) o p) (g x))
                      else x) =
                 evenperm (swap (a,b) o p)) [56]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [I_THM; o_THM]),5,7,55;
        !p.
            p permutes s
            ==> evenperm
                (\x. if x IN IMAGE f s then f (p (g x)) else x) =
                evenperm p [57]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC PERMUTES_INDUCT_STRONG),5,7,56;
        !p q.
            p permutes s /\
            q = (\x. if x IN IMAGE f s then f (p (g x)) else x)
            ==> evenperm q = evenperm p [58]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]),5,7,57;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p q. (!x. x IN s ==> q (f x) = f (p x)) /\\\n          (!y. ~(y IN IMAGE f s) ==> q y = y) <=>\n          q = \\x. if x IN IMAGE f s then (f:A->B) (p(g x)) else x")
  (fun th -> REWRITE_TAC [th])),5,7,9,58;
      (?g. !x. x IN s ==> g (f x) = x)
      ==> (!p q.
               p permutes s /\
               (!x. x IN s ==> q (f x) = f (p x)) /\
               (!y. ~(y IN IMAGE f s) ==> q y = y)
               ==> evenperm q = evenperm p) [59]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "g:B->A"))),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]))),5,4,59;
    FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    ==> (!p q.
    p permutes s /\
    (!x. x IN s ==> q (f x) = f (p x)) /\
    (!y. ~(y IN IMAGE f s) ==> q y = y)
    ==> evenperm q = evenperm p) [60]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    !p q.
    FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    ==> p permutes s /\
    (!x. x IN s ==> q (f x) = f (p x)) /\
    (!y. ~(y IN IMAGE f s) ==> q y = y)
    ==> evenperm q = evenperm p [61]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),60;
    !p q.
    (FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) /\
    p permutes s /\
    (!x. x IN s ==> q (f x) = f (p x)) /\
    (!y. ~(y IN IMAGE f s) ==> q y = y)
    ==> evenperm q = evenperm p [62]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),61;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CONJ_ASSOC]),62;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SIGN_TRANSFER = Miz3_inline.prove
 (`!(f:A->B) s p q.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        p permutes s /\
        (!x. x IN s ==> q(f x) = f(p x)) /\
        (!y. ~(y IN IMAGE f s) ==> q y = y)
        ==> sign q = sign p`,
  ("@binding:Library/permutations.ml:1130:4:SIGN_TRANSFER:0", {miz|!(f:A->B) s p q. (FINITE s /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
p permutes s /\
(forall x. x IN s ==> q (f x) = f (p x)) /\
(forall y. ~(y IN IMAGE f s) ==> q y = y)
==> sign q = sign p)
proof
  let f be A->B;
  let s be A->bool;
  let p be A->A;
  let q be B->B;
  (if evenperm p then &1 else -- &1) = (if evenperm p then &1 else -- &1) [sufficient2] by REWRITE_TAC [];
  FINITE s /\
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
  p permutes s /\
  (forall x. x IN s ==> q (f x) = f (p x)) /\
  (forall y. ~(y IN IMAGE f s) ==> q y = y)
  ==> (if evenperm q then &1 else -- &1) =
      (if evenperm p then &1 else -- &1) [sufficient] by DISCH_THEN ((o) SUBST1_TAC (MATCH_MP EVENPERM_TRANSFER)), sufficient2;
qed by REWRITE_TAC [sign], sufficient;
|miz}));;

let SIGN_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!(p:A->A) (q:B->B) s t.
        FINITE s /\ FINITE t /\ p permutes s /\ q permutes t
        ==> sign (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) =
            sign p pow CARD t * sign q pow CARD s`,

  ("@binding:Library/permutations.ml:1142:4:SIGN_CARTESIAN_PRODUCT:0", {miz|!(p:A->A) (q:B->B) s t. (FINITE s /\ FINITE t /\ p permutes s /\ q permutes t
==> sign (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) =
    sign p pow CARD t * sign q pow CARD s)
proof
  let p be A->A;
  let q be B->B;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ FINITE t /\ p permutes s /\ q permutes t [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  FINITE t [part2] by MESON_TAC, hyp;
  p permutes s [part3] by MESON_TAC, hyp;
  q permutes t [part4] by MESON_TAC, hyp;
  (\(i,j). if i IN s /\ j IN t then p i,q j else i,j) =
  (\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
  (\(i,j). if i IN s /\ j IN t then i,q j else i,j) [first]
  proof
    forall p1 p2.
        (if p1 IN s /\ p2 IN t then p p1,q p2 else p1,p2) =
        (\(i,j). if i IN s /\ j IN t then p i,j else i,j)
        (if p1 IN s /\ p2 IN t then p1,q p2 else p1,p2) [sufficient]
    proof
      let p1 be A;
      let p2 be B;
      now [sufficient2]
        assume p1 IN s /\ p2 IN t [hyp2];
        assume ~(q p2 IN t) [hyp3];
        thus p p1 = p1
        proof
          now [sufficient3]
            assume (forall x. x IN s ==> p x IN s) /\
            (forall x. ~(x IN s) ==> p x = x) /\
            (forall y. y IN s ==> (existsunique x. x IN s /\ p x = y)) [hyp4];
            assume (forall x. x IN t ==> q x IN t) /\
            (forall x. ~(x IN t) ==> q x = x) /\
            (forall y. y IN t ==> (existsunique x. x IN t /\ q x = y)) [hyp5];
            thus p p1 = p1 by ASM SET_TAC [], part, part2, hyp4, hyp5, hyp2, hyp3;
          end;
        qed by RULE_ASSUM_TAC (REWRITE_RULE [PERMUTES_ALT]), part, part2, part3, part4, hyp2, hyp3, sufficient3;
      end;
    qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [PAIR_EQ])), part, part2, part3, part4, sufficient2;
  qed by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM; o_THM], sufficient;
  sign
  ((\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
   (\(i,j). if i IN s /\ j IN t then i,q j else i,j)) =
  sign p pow CARD t * sign q pow CARD s [second]
  proof
    permutation (\(i,j). if i IN s /\ j IN t then p i,j else i,j) /\
    permutation (\(i,j). if i IN s /\ j IN t then i,q j else i,j) [first2]
    proof
      (exists s'.
           FINITE s' /\
           (\(i,j). if i IN s /\ j IN t then p i,j else i,j) permutes s') /\
      (exists s'.
           FINITE s' /\
           (\(i,j). if i IN s /\ j IN t then i,q j else i,j) permutes s') [sufficient5]
      proof
        thus exists s'.
            FINITE s' /\
            (\(i,j). if i IN s /\ j IN t then p i,j else i,j) permutes s'
        proof
          take s CROSS t;
        qed by ASM_SIMP_TAC [FINITE_CROSS_EQ; PERMUTES_CARTESIAN_PRODUCT; PERMUTES_ID], part, part2, part3;
        thus exists s'.
            FINITE s' /\
            (\(i,j). if i IN s /\ j IN t then i,q j else i,j) permutes s'
        proof
          take s CROSS t;
        qed by ASM_SIMP_TAC [FINITE_CROSS_EQ; PERMUTES_CARTESIAN_PRODUCT; PERMUTES_ID], part, part2, part4;
      end;
    qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient5;
    sign
    ((\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
     (\(i,j). if i IN s /\ j IN t then i,q j else i,j)) =
    sign (\(i,j). if i IN s /\ j IN t then p i,j else i,j) *
    sign (\(i,j). if i IN s /\ j IN t then i,q j else i,j)
    ==> sign
        ((\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
         (\(i,j). if i IN s /\ j IN t then i,q j else i,j)) =
        sign p pow CARD t * sign q pow CARD s [second2]
    proof
      sign (\(i,j). if i IN s /\ j IN t then p i,j else i,j) *
      sign (\(i,j). if i IN s /\ j IN t then i,q j else i,j) =
      sign p pow CARD t * sign q pow CARD s [sufficient6] by exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!p (s:A->bool) (t:B->bool).\\n          p permutes s /\\\\ FINITE s /\\\\ FINITE t\\n          ==> sign (\\\\(i,j). if i IN s /\\\\ j IN t then p i,j else i,j) =\\n              sign p pow CARD t\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (thenl_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (REWRITE_TAC\n                                                               [IMP_CONJ;\n                                                               RIGHT_FORALL_IMP_THM])\n                                                            (REPEAT GEN_TAC))\n                                                         (REPEAT DISCH_TAC))\n                                                      (MATCH_MP_TAC\n                                                         FINITE_INDUCT_STRONG))\n                                                   CONJ_TAC)\n                                                [then_\n                                                   (REWRITE_TAC\n                                                      [CARD_CLAUSES;\n                                                      NOT_IN_EMPTY])\n                                                   (REWRITE_TAC\n                                                      [GSYM LAMBDA_PAIR_THM;\n                                                      SIGN_ID;\n                                                      real_pow]);\n                                                then_\n                                                  (MAP_EVERY X_GEN_TAC\n                                                     [parse_term \"b:B\";\n                                                     parse_term \"t:B->bool\"])\n                                                  STRIP_TAC])\n                                             (SUBGOAL_THEN\n                                                (parse_term\n                                                   \"(\\\\(i:A,j:B). if i IN s /\\\\ j IN b INSERT t then p i,j else i,j) =\\n      (\\\\(i,j). if i IN s /\\\\ j IN {b} then p i,j else i,j) o\\n      (\\\\(i,j). if i IN s /\\\\ j IN t then p i,j else i,j)\")\n                                                SUBST1_TAC))\n                                          [then_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (then_\n                                                               (REWRITE_TAC\n                                                                  [FUN_EQ_THM;\n                                                                  FORALL_PAIR_THM;\n                                                                  o_THM])\n                                                               (MAP_EVERY\n                                                                  X_GEN_TAC\n                                                                  [parse_term\n                                                                    \"i:A\";\n                                                                  parse_term\n                                                                    \"j:B\"]))\n                                                            (ASM_CASES_TAC\n                                                               (parse_term\n                                                                  \"(i:A) IN s\")))\n                                                         (ASM_REWRITE_TAC\n                                                            [IN_INSERT]))\n                                                      (ASM_CASES_TAC\n                                                         (parse_term\n                                                            \"j:B = b\")))\n                                                   (ASM_REWRITE_TAC\n                                                      [NOT_IN_EMPTY]))\n                                                (ASM_CASES_TAC\n                                                   (parse_term \"(j:B) IN t\")))\n                                             (ASM_REWRITE_TAC []);\n                                          ALL_TAC])\n                                       (W\n                                          ((o)\n                                             ((o)\n                                                ((o) MP_TAC\n                                                   (PART_MATCH\n                                                      ((o) lhand rand)\n                                                      SIGN_COMPOSE)) lhand)\n                                             snd))) ANTS_TAC)\n                                 [then_\n                                    (then_\n                                       (then_\n                                          (thenl_\n                                             (then_\n                                                (REWRITE_TAC\n                                                   [PERMUTATION_PERMUTES])\n                                                CONJ_TAC)\n                                             [EXISTS_TAC\n                                                (parse_term\n                                                   \"(s:A->bool) CROSS {b:B}\");\n                                             EXISTS_TAC\n                                               (parse_term\n                                                  \"(s:A->bool) CROSS (t:B->bool)\")])\n                                          (ASM_REWRITE_TAC\n                                             [FINITE_CROSS_EQ; FINITE_SING]))\n                                       (MATCH_MP_TAC\n                                          PERMUTES_CARTESIAN_PRODUCT))\n                                    (ASM_REWRITE_TAC [PERMUTES_ID]);\n                                 DISCH_THEN SUBST1_TAC])\n                              (ASM_SIMP_TAC [CARD_CLAUSES; real_pow; IN_SING]))\n                           AP_THM_TAC) AP_TERM_TAC)\n                     (MATCH_MP_TAC SIGN_TRANSFER))\n                  (EXISTS_TAC (parse_term \"\\\\x:A. x,(b:B)\")))\n               (EXISTS_TAC (parse_term \"s:A->bool\")))\n            (ASM_SIMP_TAC [PAIR_EQ; IN_IMAGE; FORALL_PAIR_THM]))\n         (ASM_MESON_TAC []))) in\nlet lemma2 =\n  prove\n    ((parse_term\n        \"!p (s:A->bool) (t:B->bool).\\n          FINITE s /\\\\ p permutes t /\\\\ FINITE t\\n          ==> sign (\\\\(i:A,j:B). if i IN s /\\\\ j IN t then i,p j else i,j) =\\n              sign p pow CARD s\"),\n      (then_\n         (then_\n            (thenl_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_ (REPEAT STRIP_TAC)\n                                          (MP_TAC\n                                             (ISPECL\n                                                [parse_term \"p:B->B\";\n                                                parse_term \"t:B->bool\";\n                                                parse_term \"s:A->bool\"]\n                                                lemma1)))\n                                       (ASM_REWRITE_TAC []))\n                                    (DISCH_THEN ((o) SUBST1_TAC SYM)))\n                                 (MATCH_MP_TAC SIGN_TRANSFER))\n                              (EXISTS_TAC (parse_term \"\\\\(i:B,j:A). j,i\")))\n                           (EXISTS_TAC\n                              (parse_term \"(t:B->bool) CROSS (s:A->bool)\")))\n                        (ASM_REWRITE_TAC\n                           [FINITE_CROSS_EQ; FORALL_PAIR_THM; IN_CROSS]))\n                     (SIMP_TAC [PAIR_EQ; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM]))\n                  CONJ_TAC) [ALL_TAC; ASM_MESON_TAC []])\n            (MATCH_MP_TAC PERMUTES_CARTESIAN_PRODUCT))\n         (ASM_REWRITE_TAC [PERMUTES_ID]))) in\nASM_SIMP_TAC [lemma1; lemma2]", part, part2, part3, part4;
    qed by DISCH_THEN SUBST1_TAC, part, part2, part3, part4, sufficient6;
    (permutation (\(i,j). if i IN s /\ j IN t then p i,j else i,j) /\
     permutation (\(i,j). if i IN s /\ j IN t then i,q j else i,j)
     ==> sign
         ((\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
          (\(i,j). if i IN s /\ j IN t then i,q j else i,j)) =
         sign (\(i,j). if i IN s /\ j IN t then p i,j else i,j) *
         sign (\(i,j). if i IN s /\ j IN t then i,q j else i,j))
    ==> sign
        ((\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
         (\(i,j). if i IN s /\ j IN t then i,q j else i,j)) =
        sign p pow CARD t * sign q pow CARD s [sufficient4] by ANTS_TAC, part, part2, part3, part4, first2, second2;
  qed by W
    ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SIGN_COMPOSE)) lhand)
       snd), part, part2, part3, part4, sufficient4;
qed by SUBGOAL_THEN
  `(\(i,j). if i IN s /\ j IN t then (p:A->A) i,(q:B->B) j else i,j) =
    (\(i,j). if i IN s /\ j IN t then p i,j else i,j) o
    (\(i,j). if i IN s /\ j IN t then i,q j else i,j)`
  SUBST1_TAC, part, part2, part3, part4, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More lemmas about permutations.                                           *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_NUMSET_LE = Miz3_inline.prove
 (`!p s:num->bool. p permutes s /\ (!i. i IN s ==> p(i) <= i) ==> p = I`,
  ("@binding:Library/permutations.ml:1223:4:PERMUTES_NUMSET_LE:0", {miz|!p s. p permutes s /\ (!i. i IN s ==> p i <= i) ==> p = I [1]
proof
  !s p. p permutes s /\ (!i. i IN s ==> p i <= i) ==> p = I [2]
  proof
    let s be num->bool;
    let p be num->num;
    (!i. i IN s ==> p i <= i) ==> p permutes s ==> (!x. p x = x) [3]
    proof
      assume !i. i IN s ==> p i <= i [4];
      assume p permutes s [5];
      !n. (!m. m < n ==> p m = m) ==> p n = n [6]
      proof
        let n be num;
        (!m. m < n ==> p m = m) ==> p n = n [7]
        proof
          assume !m. m < n ==> p m = m [8];
          n IN s ==> p n = n [9]
          proof
            assume n IN s [10];
            ~(p n < n) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PERMUTES_INJECTIVE; LT_REFL]),5,4,8,10;
            n <= p n [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LT]),5,4,8,10,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM LE_ANTISYM]),5,4,8,10,12;
          ~(n IN s) ==> p n = n [13]
          proof
            assume ~(n IN s) [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [permutes]),5,4,8,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(n:num) IN s")),5,4,8,9,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,7;
      !x. (!m. m < x ==> p m = m) ==> p x = x [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "n:num")),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC num_WF),5,4,15;
    p permutes s /\ (!i. i IN s ==> p i <= i) ==> (!x. p x = x) [16]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; I_THM]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PERMUTES_NUMSET_GE = Miz3_inline.prove
 (`!p s:num->bool. p permutes s /\ (!i. i IN s ==> i <= p(i)) ==> p = I`,
  ("@binding:Library/permutations.ml:1231:4:PERMUTES_NUMSET_GE:0", {miz|forall p s. p permutes s /\ (forall i. i IN s ==> i <= p i) ==> p = I
proof
  let p be num->num;
  let s be num->bool;
  assume p permutes s /\ (forall i. i IN s ==> i <= p i) [hyp];
  inverse p permutes s /\ (forall i. i IN s ==> inverse p i <= i) [first] by ASM_MESON_TAC [PERMUTES_INVERSE; PERMUTES_INVERSES; PERMUTES_IN_IMAGE], hyp;
  inverse p = I ==> p = I [second] by ASM_MESON_TAC [PERMUTES_INVERSE_INVERSE; INVERSE_I], hyp;
  (inverse p permutes s /\ (forall i. i IN s ==> inverse p i <= i)
   ==> inverse p = I)
  ==> p = I [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (SPECL [`inverse(p:num->num)`; `s:num->bool`]
     PERMUTES_NUMSET_LE), hyp, sufficient;
|miz}));;

let IMAGE_INVERSE_PERMUTATIONS = Miz3_inline.prove
 (`!s:A->bool. {inverse p | p permutes s} = {p | p permutes s}`,
  ("@binding:Library/permutations.ml:1239:4:IMAGE_INVERSE_PERMUTATIONS:0", {miz|!(s:A->bool). ({inverse p | p permutes s} = {p | p permutes s}) by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN MESON_TAC [PERMUTES_INVERSE_INVERSE; PERMUTES_INVERSE]);
|miz}));;

let IMAGE_COMPOSE_PERMUTATIONS_L = Miz3_inline.prove
 (`!s q:A->A. q permutes s ==> {q o p | p permutes s} = {p | p permutes s}`,
  ("@binding:Library/permutations.ml:1244:4:IMAGE_COMPOSE_PERMUTATIONS_L:0", {miz|!(s:A->bool) q. (q permutes s ==> {q o p | p permutes s} = {p | p permutes s})
proof
  forall s (q :A->A).
      (q :A->A) permutes s
      ==> (forall x.
               (exists p. p permutes s /\ x = (q :A->A) o p) <=>
               x permutes s) [sufficient]
  proof
    let s be A->bool;
    let q be A->A;
    assume q permutes s [hyp];
    now [sufficient2]
      let p be A->A;
      thus (exists p'. p' permutes s /\ p = q o p') <=> p permutes s
      proof
        (exists p'. p' permutes s /\ p = q o p') ==> p permutes s [forward] by ASM_MESON_TAC [PERMUTES_COMPOSE], hyp;
        now [backward]
          assume p permutes s [hyp2];
          thus exists p'. p' permutes s /\ p = q o p'
          proof
            take inverse q o p;
          qed by (ASM_SIMP_TAC [o_ASSOC; PERMUTES_INVERSE; PERMUTES_COMPOSE] THEN ASM_MESON_TAC [PERMUTES_INVERSES_o; I_O_ID]), hyp, hyp2;
        end;
      qed by EQ_TAC, forward, backward;
    end;
  qed by X_GEN_TAC `p:A->A`, hyp, sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient;
|miz}));;

let IMAGE_COMPOSE_PERMUTATIONS_R = Miz3_inline.prove
 (`!s q:A->A. q permutes s ==> {p o q | p permutes s} = {p | p permutes s}`,
  ("@binding:Library/permutations.ml:1253:4:IMAGE_COMPOSE_PERMUTATIONS_R:0", {miz|!(s:A->bool) q. (q permutes s ==> {p o q | p permutes s} = {p | p permutes s})
proof
  forall s (q :A->A).
      (q :A->A) permutes s
      ==> (forall x.
               (exists p. p permutes s /\ x = p o (q :A->A)) <=>
               x permutes s) [sufficient]
  proof
    let s be A->bool;
    let q be A->A;
    assume q permutes s [hyp];
    now [sufficient2]
      let p be A->A;
      thus (exists p'. p' permutes s /\ p = p' o q) <=> p permutes s
      proof
        (exists p'. p' permutes s /\ p = p' o q) ==> p permutes s [forward] by ASM_MESON_TAC [PERMUTES_COMPOSE], hyp;
        now [backward]
          assume p permutes s [hyp2];
          thus exists p'. p' permutes s /\ p = p' o q
          proof
            take p o inverse q;
          qed by (ASM_SIMP_TAC [GSYM o_ASSOC; PERMUTES_INVERSE; PERMUTES_COMPOSE] THEN ASM_MESON_TAC [PERMUTES_INVERSES_o; I_O_ID]), hyp, hyp2;
        end;
      qed by EQ_TAC, forward, backward;
    end;
  qed by X_GEN_TAC `p:A->A`, hyp, sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient;
|miz}));;

let PERMUTES_IN_NUMSEG = Miz3_inline.prove
 (`!p n i. p permutes 1..n /\ i IN 1..n ==> 1 <= p(i) /\ p(i) <= n`,
  ("@binding:Library/permutations.ml:1262:4:PERMUTES_IN_NUMSEG:0", {miz|forall p n i. p permutes 1..n /\ i IN 1..n ==> 1 <= p i /\ p i <= n by (REWRITE_TAC [permutes; IN_NUMSEG] THEN MESON_TAC []);
|miz}));;

let SUM_PERMUTATIONS_INVERSE = Miz3_inline.prove
 (`!f m n. sum {p | p permutes m..n} f =
           sum {p | p permutes m..n} (\p. f(inverse p))`,
  ("@binding:Library/permutations.ml:1266:4:SUM_PERMUTATIONS_INVERSE:0", {miz|forall f m n.
    sum {p | p permutes m..n} f =
    sum {p | p permutes m..n} (\p. f (inverse p))
proof
  let f be (num->num)->real;
  let m n be num;
  forall x y.
      x IN {p | p permutes m..n} /\
      y IN {p | p permutes m..n} /\
      inverse x = inverse y
      ==> x = y [sufficient4] by (SIMP_TAC [FINITE_PERMUTATIONS; FINITE_NUMSEG; IN_ELIM_THM] THEN MESON_TAC [PERMUTES_INVERSE_INVERSE]);
  sum (IMAGE inverse {p | p permutes m..n}) f =
  sum {p | p permutes m..n} (f o inverse) [sufficient3] by MATCH_MP_TAC SUM_IMAGE, sufficient4;
  sum (IMAGE inverse {p | p permutes m..n}) f =
  sum {p | p permutes m..n} (\p. f (inverse p)) [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM o_DEF], sufficient3;
  sum {inverse p | p permutes m..n} f =
  sum {p | p permutes m..n} (\p. f (inverse p)) [sufficient] by GEN_REWRITE_TAC (funpow 2 LAND_CONV)
    [SET_RULE `{f x | p x} = IMAGE f {x | p x}`], sufficient2;
qed by GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM IMAGE_INVERSE_PERMUTATIONS], sufficient;
|miz}));;

let SUM_PERMUTATIONS_COMPOSE_L = Miz3_inline.prove
 (`!f m n q.
        q permutes m..n
        ==> sum {p | p permutes m..n} f =
            sum {p | p permutes m..n} (\p. f(q o p))`,
  ("@binding:Library/permutations.ml:1278:4:SUM_PERMUTATIONS_COMPOSE_L:0", {miz|!f m n q.
    q permutes m..n
    ==> sum {p | p permutes m..n} f =
        sum {p | p permutes m..n} (\p. f (q o p)) [1]
proof
  !m n f q.
      q permutes m..n
      ==> sum {p | p permutes m..n} f =
          sum {p | p permutes m..n} (\p. f (q o p)) [2]
  proof
    let m n be num;
    let f be (num->num)->real;
    let q be num->num;
    assume q permutes m..n [3];
    !x y. q o x = q o y ==> y permutes m..n ==> x permutes m..n ==> x = y [4]
    proof
      let x y be num->num;
      assume q o x = q o y [5];
      assume y permutes m..n [6];
      assume x permutes m..n [7];
      I o x = I o y ==> x = y [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [I_O_ID]),3,7,6;
      (inverse q o q) o x = (inverse q o q) o y ==> x = y [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM ((o) (CONJUNCTS_THEN SUBST1_TAC) (MATCH_MP PERMUTES_INVERSES_o))),3,7,6,8;
      (\p. inverse q o p) (q o x) = (\p. inverse q o p) (q o y)
      ==> x = y [10]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_ASSOC])),3,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "\\p:num->num. inverse(q:num->num) o p")))),3,7,6,5,10;
    !x y. x permutes m..n /\ y permutes m..n /\ q o x = q o y ==> x = y [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
    !x y.
    x IN {p | p permutes m..n} /\
    y IN {p | p permutes m..n} /\
    (\p. q o p) x = (\p. q o p) y
    ==> x = y [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [FINITE_PERMUTATIONS; FINITE_NUMSEG; IN_ELIM_THM])),3,11;
    sum (IMAGE (\p. q o p) {p | p permutes m..n}) f =
    sum {p | p permutes m..n} (f o (\p. q o p)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_IMAGE),3,12;
    sum (IMAGE (\p. q o p) {p | p permutes m..n}) f =
    sum {p | p permutes m..n} (\p. f (q o p)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM o_DEF]),3,13;
    sum {q o p | p permutes m..n} f = sum {p | p permutes m..n} (\p. f (q o p)) [15] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV)
  [SET_RULE (parse_term "{f x | p x} = IMAGE f {x | p x}")]),3,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC (funpow 2 LAND_CONV)
       [GSYM (MATCH_MP IMAGE_COMPOSE_PERMUTATIONS_L th)])),3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUM_PERMUTATIONS_COMPOSE_R = Miz3_inline.prove
 (`!f m n q.
        q permutes m..n
        ==> sum {p | p permutes m..n} f =
            sum {p | p permutes m..n} (\p. f(p o q))`,
  ("@binding:Library/permutations.ml:1297:4:SUM_PERMUTATIONS_COMPOSE_R:0", {miz|!f m n q.
    q permutes m..n
    ==> sum {p | p permutes m..n} f =
        sum {p | p permutes m..n} (\p. f (p o q)) [1]
proof
  !m n f q.
      q permutes m..n
      ==> sum {p | p permutes m..n} f =
          sum {p | p permutes m..n} (\p. f (p o q)) [2]
  proof
    let m n be num;
    let f be (num->num)->real;
    let q be num->num;
    assume q permutes m..n [3];
    !x y. x o q = y o q ==> y permutes m..n ==> x permutes m..n ==> x = y [4]
    proof
      let x y be num->num;
      assume x o q = y o q [5];
      assume y permutes m..n [6];
      assume x permutes m..n [7];
      x o I = y o I ==> x = y [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [I_O_ID]),3,7,6;
      x o q o inverse q = y o q o inverse q ==> x = y [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM ((o) (CONJUNCTS_THEN SUBST1_TAC) (MATCH_MP PERMUTES_INVERSES_o))),3,7,6,8;
      (\p. p o inverse q) (x o q) = (\p. p o inverse q) (y o q)
      ==> x = y [10]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM o_ASSOC])),3,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "\\p:num->num. p o inverse(q:num->num)")))),3,7,6,5,10;
    !x y. x permutes m..n /\ y permutes m..n /\ x o q = y o q ==> x = y [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
    !x y.
    x IN {p | p permutes m..n} /\
    y IN {p | p permutes m..n} /\
    (\p. p o q) x = (\p. p o q) y
    ==> x = y [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [FINITE_PERMUTATIONS; FINITE_NUMSEG; IN_ELIM_THM])),3,11;
    sum (IMAGE (\p. p o q) {p | p permutes m..n}) f =
    sum {p | p permutes m..n} (f o (\p. p o q)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_IMAGE),3,12;
    sum (IMAGE (\p. p o q) {p | p permutes m..n}) f =
    sum {p | p permutes m..n} (\p. f (p o q)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM o_DEF]),3,13;
    sum {p o q | p permutes m..n} f = sum {p | p permutes m..n} (\p. f (p o q)) [15] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV)
  [SET_RULE (parse_term "{f x | p x} = IMAGE f {x | p x}")]),3,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC (funpow 2 LAND_CONV)
       [GSYM (MATCH_MP IMAGE_COMPOSE_PERMUTATIONS_R th)])),3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_EVEN_PERMUTATIONS = Miz3_inline.prove
 (`!s:A->bool. FINITE s /\ 2 <= CARD s
               ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT(CARD s)`,
  ("@binding:Library/permutations.ml:1316:4:CARD_EVEN_PERMUTATIONS:0", {miz|(!(s :A->bool).
 FINITE s /\ 2 <= CARD s
 ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT (CARD s)) [1]
proof
  (!(s :A->bool).
   2 <= CARD s
   ==> FINITE s
   ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT (CARD s)) [2]
  proof
    let s be A->bool;
    assume 2 <= CARD s [3];
    assume FINITE s [4];
    (?t. t SUBSET s /\ (?a a'. ~(a = a') /\ t = {a, a'}))
    ==> (?a b. a IN s /\ b IN s /\ ~(a = b)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,3;
    ((FINITE s ==> 2 <= CARD s) ==> (?t. t SUBSET s /\ t HAS_SIZE 2))
    ==> (?a b. a IN s /\ b IN s /\ ~(a = b)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE_CONV (parse_term "s HAS_SIZE 2")]),4,3,5;
    ?a b. a IN s /\ b IN s /\ ~(a = b) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "2"; parse_term "s:A->bool"] CHOOSE_SUBSET_STRONG)),4,3,6;
    !b a.
    ~(a = b)
    ==> b IN s
    ==> a IN s
    ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT (CARD s) [8]
    proof
      let b a be A;
      assume ~(a = b) [9];
      assume b IN s [10];
      assume a IN s [11];
      !p. p permutes s ==> permutation p [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PERMUTATION_PERMUTES]),4,3,11,10,9;
      (!p. p permutes s ==> permutation p)
      ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT (CARD s) [13]
      proof
        assume !p. p permutes s ==> permutation p [14];
        !Q. FINITE {p | p IN {p | p permutes s} /\ Q p} [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_PERMUTATIONS]),4,3,11,10,9,14;
        !Q. FINITE {p | p permutes s /\ Q p} [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{p | p permutes s /\\ Q p} =\n                            {p | p IN {p | p permutes s} /\\ Q p}")]),4,3,11,10,9,14,15;
        (!Q. FINITE {p | p permutes s /\ Q p})
        ==> 2 * CARD {p | p permutes s /\ evenperm p} = FACT (CARD s) [17]
        proof
          assume !Q. FINITE {p | p permutes s /\ Q p} [18];
          !p. p permutes s ==> evenperm p \/ ~evenperm p [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC TAUT),4,3,11,10,9,14,18;
          (!(p :A->A).
           p permutes s ==> (\(p :A->A). swap (a,b) o p) p permutes s) /\
          (!(p :A->A).
           (\(p :A->A). swap (a,b) o p)
           ((\(p :A->A). swap (a,b) o p) p) =
           p) /\
          (!(p :A->A).
           p permutes s
           ==> evenperm p \/ evenperm ((\(p :A->A). swap (a,b) o p) p)) [20] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [PERMUTES_COMPOSE;
  PERMUTES_SWAP;
  SWAP_IDEMPOTENT;
  o_ASSOC;
  I_O_ID;
  EVENPERM_COMPOSE;
  PERMUTATION_SWAP;
  EVENPERM_SWAP])),4,3,11,10,9,14,18,19;
          {p | p permutes s} =
          {p | p permutes s /\ evenperm p} UNION
          IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. P x ==> P(f x)) /\\ (!x. f(f x) = x) /\\\n      (!x. P x ==> Q x \\/ Q(f x))\n      ==> {x | P x} = {x | P x /\\ Q x} UNION IMAGE f {x | P x /\\ Q x}"))),4,3,11,10,9,14,18,20;
          CARD {p | p permutes s} =
          CARD
          ({p | p permutes s /\ evenperm p} UNION
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,11,10,9,14,18,21;
          FACT (CARD s) =
          CARD
          ({p | p permutes s /\ evenperm p} UNION
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP CARD_PERMUTATIONS))),4,3,11,10,9,14,18,22;
          !p.
              p permutes s /\ evenperm p
              ==> ~(swap (a,b) o p permutes s /\ evenperm (swap (a,b))) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EVENPERM_SWAP]),4,3,11,10,9,14,18;
          !p.
              p permutes s /\ evenperm p
              ==> ~((\p. swap (a,b) o p) p permutes s /\
                    evenperm ((\p. swap (a,b) o p) p)) [25]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; EVENPERM_COMPOSE; PERMUTATION_SWAP])),4,3,11,10,9,14,18,24;
          {p | p permutes s /\ evenperm p} INTER
          IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p} =
          {} [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. P x ==> ~P(f x)) ==> {x | P x} INTER IMAGE f {x | P x} = {}"))),4,3,11,10,9,14,18,25;
          !x. swap (a,b) o (\(y :A->A). swap (a,b) o y) x = x [27]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SWAP_IDEMPOTENT; o_ASSOC; I_O_ID])),4,3,11,10,9,14,18;
          !x y.
              (x permutes s /\ evenperm x) /\
              (y permutes s /\ evenperm y) /\
              swap (a,b) o x = swap (a,b) o y
              ==> x = y [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x. f(f x) = x) ==> (!x y. P x /\\ P y /\\ f x = f y ==> x = y)"))),4,3,11,10,9,14,18,27;
          (!x y.
               x IN {p | p permutes s /\ evenperm p} /\
               y IN {p | p permutes s /\ evenperm p} /\
               (\p. swap (a,b) o p) x = (\p. swap (a,b) o p) y
               ==> x = y) /\
          FINITE {p | p permutes s /\ evenperm p} [29]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM])),4,3,11,10,9,14,18,28;
          CARD
          (IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) =
          CARD {p | p permutes s /\ evenperm p} [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ),4,3,11,10,9,14,18,29;
          2 * CARD {p | p permutes s /\ evenperm p} =
          CARD {p | p permutes s /\ evenperm p} +
          CARD
          (IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "b = a ==> 2 * a = a + b"))),4,3,11,10,9,14,18,30;
          CARD
          ({p | p permutes s /\ evenperm p} UNION
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) =
          CARD {p | p permutes s /\ evenperm p} +
          CARD
          (IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p})
          ==> 2 * CARD {p | p permutes s /\ evenperm p} =
              CARD
              ({p | p permutes s /\ evenperm p} UNION
               IMAGE (\p. swap (a,b) o p)
               {p | p permutes s /\ evenperm p}) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,11,10,9,14,18,31;
          ({p | p permutes s /\ evenperm p} INTER
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p} =
           {}
           ==> CARD
               ({p | p permutes s /\ evenperm p} UNION
                IMAGE (\p. swap (a,b) o p)
                {p | p permutes s /\ evenperm p}) =
               CARD {p | p permutes s /\ evenperm p} +
               CARD
               (IMAGE (\p. swap (a,b) o p)
               {p | p permutes s /\ evenperm p}))
          ==> 2 * CARD {p | p permutes s /\ evenperm p} =
              CARD
              ({p | p permutes s /\ evenperm p} UNION
               IMAGE (\p. swap (a,b) o p)
               {p | p permutes s /\ evenperm p}) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,11,10,9,14,18,26,32;
          (FINITE {p | p permutes s /\ evenperm p} /\
           FINITE
           (IMAGE (\p. swap (a,b) o p)
           {p | p permutes s /\ evenperm p}) /\
           {p | p permutes s /\ evenperm p} INTER
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p} =
           {}
           ==> CARD
               ({p | p permutes s /\ evenperm p} UNION
                IMAGE (\p. swap (a,b) o p)
                {p | p permutes s /\ evenperm p}) =
               CARD {p | p permutes s /\ evenperm p} +
               CARD
               (IMAGE (\p. swap (a,b) o p)
               {p | p permutes s /\ evenperm p}))
          ==> 2 * CARD {p | p permutes s /\ evenperm p} =
              CARD
              ({p | p permutes s /\ evenperm p} UNION
               IMAGE (\p. swap (a,b) o p)
               {p | p permutes s /\ evenperm p}) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE]),4,3,11,10,9,14,18,33;
          2 * CARD {p | p permutes s /\ evenperm p} =
          CARD
          ({p | p permutes s /\ evenperm p} UNION
           IMAGE (\p. swap (a,b) o p) {p | p permutes s /\ evenperm p}) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) CARD_UNION)) rand) snd)),4,3,11,10,9,14,18,34;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FACT(CARD s) = CARD ({p | p permutes s /\\ evenperm p} UNION\n                         IMAGE (\\p. swap(a:A,b) o p)\n                               {p | p permutes s /\\ evenperm p})")
  SUBST1_TAC),4,3,11,10,9,14,18,23,35;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!Q. FINITE {p:A->A | p permutes s /\\ Q p}")
  ASSUME_TAC),4,3,11,10,9,14,16,17;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!p:A->A. p permutes s ==> permutation p")
  ASSUME_TAC),4,3,11,10,9,12,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?a b:A. a IN s /\\ b IN s /\\ ~(a = b)")
  STRIP_ASSUME_TAC),4,3,7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The special case of involutions.                                          *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_INVOLUTION = Miz3_inline.prove
 (`!p s:A->bool. (!x. p(p x) = x) /\ (!x. ~(x IN s) ==> p x = x)
                 ==> p permutes s`,
  ("@binding:Library/permutations.ml:1361:4:PERMUTES_INVOLUTION:0", {miz|!(p:A->A) s. ((forall x. p (p x) = x) /\ (forall x. ~(x IN s) ==> p x = x)
==> p permutes s)
proof
  let p be A->A;
  let s be A->bool;
  assume (forall x. p (p x) = x) /\ (forall x. ~(x IN s) ==> p x = x) [hyp];
  exists q.
      (forall x. x IN s ==> p x IN s) /\
      (forall x. ~(x IN s) ==> p x = x) /\
      (forall x. x IN s ==> q x IN s) /\
      (forall x. ~(x IN s) ==> q x = x) /\
      (forall x. p (q x) = x) /\
      (forall x. q (p x) = x) [sufficient]
  proof
    take p;
  qed by ASM_MESON_TAC [], hyp;
qed by MATCH_MP_TAC PERMUTES_BIJECTIONS, sufficient;
|miz}));;

let SIGN_INVOLUTION = Miz3_inline.prove
 (`!p:A->A s. FINITE s /\ (!x. p(p x) = x) /\ (!x. ~(x IN s) ==> p x = x)
              ==> sign p = --(&1) pow (CARD {x | ~(p x = x)} DIV 2)`,
  ("@binding:Library/permutations.ml:1367:4:SIGN_INVOLUTION:0", {miz|!p (s :A->bool).
    FINITE (s :A->bool) /\
    (!x. p (p x) = x) /\
    (!x. ~(x IN (s :A->bool)) ==> p x = x)
    ==> sign p =
        real_pow (real_neg (real_of_num 1))
        (CARD {x | ~(p x = x)} DIV 2) [1]
proof
  (!(s :A->bool).
   !p.
       FINITE s /\ (!x. p (p x) = x) /\ (!x. ~(x IN s) ==> p x = x)
       ==> sign p =
           real_pow (real_neg (real_of_num 1))
           (CARD {x | ~(p x = x)} DIV 2)) [2]
  proof
    let s be A->bool;
    (!(s' :A->bool).
    CARD s' < CARD s
    ==> (!p.
    FINITE s' /\ (!x. p (p x) = x) /\ (!x. ~(x IN s') ==> p x = x)
    ==> sign p =
        real_pow (real_neg (real_of_num 1))
        (CARD {x | ~(p x = x)} DIV 2)))
    ==> (!p.
    FINITE s /\ (!x. p (p x) = x) /\ (!x. ~(x IN s) ==> p x = x)
    ==> sign p =
       real_pow (real_neg (real_of_num 1))
       (CARD {x | ~(p x = x)} DIV 2)) [3]
    proof
      assume (!(s' :A->bool).
              CARD s' < CARD s
              ==> (!p.
                       FINITE s' /\
                       (!x. p (p x) = x) /\
                       (!x. ~(x IN s') ==> p x = x)
                       ==> sign p =
                           real_pow (real_neg (real_of_num 1))
                           (CARD {x | ~(p x = x)} DIV 2))) [4];
      !p.
          (!x. ~(x IN s) ==> p x = x)
          ==> (!x. p (p x) = x)
          ==> FINITE s
          ==> sign p =
              real_pow (real_neg (real_of_num 1))
              (CARD {x | ~(p x = x)} DIV 2) [5]
      proof
        let p be A->A;
        assume !x. ~(x IN s) ==> p x = x [6];
        assume !x. p (p x) = x [7];
        assume FINITE s [8];
        p = I
        ==> sign p =
            real_pow (real_neg (real_of_num 1))
            (CARD {x | ~(p x = x)} DIV 2) [9]
        proof
          assume p = I [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [I_THM; EMPTY_GSPEC; CARD_CLAUSES; SIGN_I; DIV_0; real_pow; ARITH_EQ]),4,8,7,6,10;
        ~(p = I)
        ==> sign p =
            real_pow (real_neg (real_of_num 1))
            (CARD {x | ~(p x = x)} DIV 2) [11]
        proof
          assume ~(p = I) [12];
          !a.
              ~(p a = a)
              ==> sign p =
                  real_pow (real_neg (real_of_num 1))
                  (CARD {x | ~(p x = x)} DIV 2) [13]
          proof
            let a be A;
            ~(p a = a)
            ==> sign p =
                real_pow (real_neg (real_of_num 1))
                (CARD {x | ~(p x = x)} DIV 2) [14]
            proof
              assume ~(p a = a) [15];
              a IN s /\ p a IN s [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,8,7,6,15;
              p a IN s
              ==> a IN s
              ==> sign p =
                  real_pow (real_neg (real_of_num 1))
                  (CARD {x | ~(p x = x)} DIV 2) [17]
              proof
                assume p a IN s [18];
                assume a IN s [19];
                ~(s = {}) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,15,19,18;
                permutation p [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PERMUTATION_PERMUTES; PERMUTES_INVOLUTION]),8,7,6,15,19,18;
                permutation p
                ==> (!p'.
                         (!x. p' (p' x) = x) /\
                         (!x.
                              ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                              ==> p' x = x)
                         ==> sign p' =
                             real_pow (real_neg (real_of_num 1))
                             (CARD {x | ~(p' x = x)} DIV 2))
                ==> sign p =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [22]
                proof
                  assume permutation p [23];
                  (!x.
                       p
                       (if p
                           (if x = a
                            then p a
                            else if x = p a then a else x) =
                           a
                        then p a
                        else if p
                                (if x = a
                                 then p a
                                 else if x = p a then a else x) =
                                p a
                             then a
                             else p
                                  (if x = a
                                   then p a
                                   else if x = p a then a else x)) =
                       x) /\
                  (!x.
                       ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                       ==> p
                           (if x = a
                            then p a
                            else if x = p a then a else x) =
                           x) [24]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,15,19,18,23;
                  {x | ~(p
                         (if x = a
                          then p a
                          else if x = p a then a else x) =
                         x)} =
                  {x | ~(p x = x)} DELETE a DELETE p a [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,15,19,18,23;
                  FINITE s /\ {x | ~(p x = x)} SUBSET s [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,15,19,18,23;
                  ?t. FINITE t /\ {x | ~(p x = x)} SUBSET t [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:A->bool")),8,7,6,15,19,18,23,26;
                  FINITE {x | ~(p x = x)} [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,7,6,15,19,18,23,27;
                  FINITE {x | ~(p x = x)}
                  ==> real_mul (real_neg (real_of_num 1))
                      (real_pow (real_neg (real_of_num 1))
                      (CARD ({x | ~(p x = x)} DELETE a DELETE p a) DIV
                       2)) =
                      real_pow (real_neg (real_of_num 1))
                      (CARD {x | ~(p x = x)} DIV 2) [29]
                  proof
                    assume FINITE {x | ~(p x = x)} [30];
                    2 <= SUC (SUC 0) [31]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),8,7,6,15,19,18,23,30;
                    2 <= CARD {a, p a} [32]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; IN_SING; NOT_IN_EMPTY]),8,7,6,15,19,18,23,30,31;
                    {a, p a} SUBSET {x | ~(p x = x)} /\
                    FINITE {x | ~(p x = x)} [33]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,15,19,18,23,30;
                    CARD {a, p a} <= CARD {x | ~(p x = x)} [34]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),8,7,6,15,19,18,23,30,33;
                    2 <= CARD {a, p a} /\
                    CARD {a, p a} <= CARD {x | ~(p x = x)} [35]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,15,19,18,23,30,32,34;
                    2 <= CARD {x | ~(p x = x)} [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD {a:A,p a}")),8,7,6,15,19,18,23,30,35;
                    CARD {x | ~(p x = x)} - 1 - 1 + 2 =
                    CARD {x | ~(p x = x)} [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 <= n ==> n - 1 - 1 + 2 = n"))),8,7,6,15,19,18,23,30,36;
                    SUC ((CARD {x | ~(p x = x)} - 1 - 1) DIV 2) =
                    CARD {x | ~(p x = x)} DIV 2 [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "m + 2 = n ==> SUC(m DIV 2) = n DIV 2"))),8,7,6,15,19,18,23,30,37;
                    real_pow (real_neg (real_of_num 1))
                    (SUC ((CARD {x | ~(p x = x)} - 1 - 1) DIV 2)) =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,7,6,15,19,18,23,30,38;
                    real_mul (real_neg (real_of_num 1))
                    (real_pow (real_neg (real_of_num 1))
                    ((CARD {x | ~(p x = x)} - 1 - 1) DIV 2)) =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),8,7,6,15,19,18,23,30,39;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; IN_ELIM_THM; FINITE_DELETE; IN_DELETE]),8,7,6,15,19,18,23,30,40;
                  real_mul (real_neg (real_of_num 1))
                  (real_pow (real_neg (real_of_num 1))
                  (CARD ({x | ~(p x = x)} DELETE a DELETE p a) DIV 2)) =
                  real_pow (real_neg (real_of_num 1))
                  (CARD {x | ~(p x = x)} DIV 2) [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {x:A | ~(p x = x)}") ASSUME_TAC),8,7,6,15,19,18,23,28,29;
                  real_mul (real_neg (real_of_num 1))
                  (real_pow (real_neg (real_of_num 1))
                  (CARD
                   {x | ~(p
                          (if x = a
                           then p a
                           else if x = p a then a else x) =
                          x)} DIV
                   2)) =
                  real_pow (real_neg (real_of_num 1))
                  (CARD {x | ~(p x = x)} DIV 2) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | ~(p (if x = a then p a else if x = p a then a else x) = x)} =\n    {x:A | ~(p x = x)} DELETE a DELETE (p a)")
  SUBST1_TAC),8,7,6,15,19,18,23,25,41;
                  real_mul (sign p) (real_neg (real_of_num 1)) =
                  real_pow (real_neg (real_of_num 1))
                  (CARD
                   {x | ~(p
                          (if x = a
                           then p a
                           else if x = p a then a else x) =
                          x)} DIV
                   2)
                  ==> sign p =
                      real_pow (real_neg (real_of_num 1))
                      (CARD {x | ~(p x = x)} DIV 2) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_RING (parse_term "-- &1 * a:real = b ==> s * -- &1 = a ==> s = b"))),8,7,6,15,19,18,23,42;
                  ((!x.
                        p
                        (if p
                            (if x = a
                             then p a
                             else if x = p a then a else x) =
                            a
                         then p a
                         else if p
                                 (if x = a
                                  then p a
                                  else if x = p a then a else x) =
                                 p a
                              then a
                              else p
                                   (if x = a
                                    then p a
                                    else if x = p a then a else x)) =
                        x) /\
                   (!x.
                        ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                        ==> p
                            (if x = a
                             then p a
                             else if x = p a then a else x) =
                            x)
                   ==> real_mul (sign p) (real_neg (real_of_num 1)) =
                       real_pow (real_neg (real_of_num 1))
                       (CARD
                        {x | ~(p
                               (if x = a
                                then p a
                                else if x = p a then a else x) =
                               x)} DIV
                        2))
                  ==> sign p =
                      real_pow (real_neg (real_of_num 1))
                      (CARD {x | ~(p x = x)} DIV 2) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,7,6,15,19,18,23,24,43;
                  ((!x. (p o swap (a,p a)) ((p o swap (a,p a)) x) = x) /\
                   (!x.
                        ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                        ==> (p o swap (a,p a)) x = x)
                   ==> real_mul (sign p) (real_neg (real_of_num 1)) =
                       real_pow (real_neg (real_of_num 1))
                       (CARD {x | ~((p o swap (a,p a)) x = x)} DIV 2))
                  ==> sign p =
                      real_pow (real_neg (real_of_num 1))
                      (CARD {x | ~(p x = x)} DIV 2) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; swap]),8,7,6,15,19,18,23,44;
                  ((!x. (p o swap (a,p a)) ((p o swap (a,p a)) x) = x) /\
                   (!x.
                        ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                        ==> (p o swap (a,p a)) x = x)
                   ==> sign (p o swap (a,p a)) =
                       real_pow (real_neg (real_of_num 1))
                       (CARD {x | ~((p o swap (a,p a)) x = x)} DIV 2))
                  ==> sign p =
                      real_pow (real_neg (real_of_num 1))
                      (CARD {x | ~(p x = x)} DIV 2) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SIGN_COMPOSE; PERMUTATION_SWAP; SIGN_SWAP]),8,7,6,15,19,18,23,45;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p o swap(a:A,p a)")))),8,7,6,15,19,18,23,46;
                (!p'.
                     (!x. p' (p' x) = x) /\
                     (!x.
                          ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                          ==> p' x = x)
                     ==> sign p' =
                         real_pow (real_neg (real_of_num 1))
                         (CARD {x | ~(p' x = x)} DIV 2))
                ==> sign p =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "permutation(p:A->A)") ASSUME_TAC),8,7,6,15,19,18,21,22;
                (~(s = {})
                 ==> (!p'.
                          (!x. p' (p' x) = x) /\
                          (!x.
                               ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                               ==> p' x = x)
                          ==> sign p' =
                              real_pow (real_neg (real_of_num 1))
                              (CARD {x | ~(p' x = x)} DIV 2)))
                ==> sign p =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,7,6,15,19,18,20,47;
                (CARD s - 1 - 1 < CARD s
                 ==> (!p'.
                          (!x. p' (p' x) = x) /\
                          (!x.
                               ~((x IN s /\ ~(x = a)) /\ ~(x = p a))
                               ==> p' x = x)
                          ==> sign p' =
                              real_pow (real_neg (real_of_num 1))
                              (CARD {x | ~(p' x = x)} DIV 2)))
                ==> sign p =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CARD_EQ_0; ARITH_RULE (parse_term "n - 1 - 1 < n <=> ~(n = 0)")]),8,7,6,15,19,18,48;
                (CARD (s DELETE a DELETE p a) < CARD s
                 ==> (!p'.
                          FINITE (s DELETE a DELETE p a) /\
                          (!x. p' (p' x) = x) /\
                          (!x.
                               ~(x IN s DELETE a DELETE p a)
                               ==> p' x = x)
                          ==> sign p' =
                              real_pow (real_neg (real_of_num 1))
                              (CARD {x | ~(p' x = x)} DIV 2)))
                ==> sign p =
                    real_pow (real_neg (real_of_num 1))
                    (CARD {x | ~(p x = x)} DIV 2) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; FINITE_DELETE; IN_DELETE]),8,7,6,15,19,18,49;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (a:A) DELETE (p a)")))),4,8,7,6,15,19,18,50;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:A) IN s /\\ p a IN s") STRIP_ASSUME_TAC),4,8,7,6,15,16,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,8,7,6,14;
          !x.
              ~(p x = x)
              ==> sign p =
                  real_pow (real_neg (real_of_num 1))
                  (CARD {x | ~(p x = x)} DIV 2) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),4,8,7,6,13;
          ~(!x. p x = I x)
          ==> sign p =
              real_pow (real_neg (real_of_num 1))
              (CARD {x | ~(p x = x)} DIV 2) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; I_THM; NOT_FORALL_THM]),4,8,7,6,51;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]))),4,8,7,6,12,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:A->A = I")),4,8,7,6,9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "CARD(s:A->bool)")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cyclic permutations realized via modular addition.                        *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_CYCLIC = Miz3_inline.prove
 (`!n. (\i. if i < n then (i + 1) MOD n else i) permutes {i | i < n}`,
  ("@binding:Library/permutations.ml:1410:4:PERMUTES_CYCLIC:0", {miz|forall n. (\i. if i < n then (i + 1) MOD n else i) permutes {i | i < n}
proof
  let n be num;
  (forall x. x < n ==> (x + 1) MOD n < n) /\
  (forall x y.
       x < n ==> y < n ==> (x + 1) MOD n = (y + 1) MOD n ==> x = y) [sufficient3] by (SIMP_TAC [MOD_CASES; ARITH_RULE `x < n ==> x + 1 < 2 * n`] THEN ARITH_TAC);
  (forall x. ~(x < n) ==> (if x < n then (x + 1) MOD n else x) = x) /\
  (forall x. x < n ==> (if x < n then (x + 1) MOD n else x) < n) /\
  (forall x y.
       x < n
       ==> y < n
       ==> (if x < n then (x + 1) MOD n else x) =
           (if y < n then (y + 1) MOD n else y)
       ==> x = y) [sufficient2] by SIMP_TAC [], sufficient3;
  (forall x.
       ~(x IN {i | i < n}) ==> (if x < n then (x + 1) MOD n else x) = x) /\
  (forall x.
       x IN {i | i < n}
       ==> (if x < n then (x + 1) MOD n else x) IN {i | i < n}) /\
  (forall x y.
       x IN {i | i < n} /\
       y IN {i | i < n} /\
       (if x < n then (x + 1) MOD n else x) =
       (if y < n then (y + 1) MOD n else y)
       ==> x = y) [sufficient] by REWRITE_TAC [IMP_CONJ; IN_ELIM_THM], sufficient2;
qed by SIMP_TAC [PERMUTES_FINITE_INJECTIVE; FINITE_NUMSEG_LT], sufficient;
|miz}));;

let PERMUTES_CYCLIC_N = Miz3_inline.prove
 (`!n k. (\i. if i < n then (i + k) MOD n else i) permutes {i | i < n}`,
  ("@binding:Library/permutations.ml:1416:4:PERMUTES_CYCLIC_N:0", {miz|!n k. (\i. if i < n then (i + k) MOD n else i) permutes {i | i < n} [1]
proof
  let n be num;
  (\i. if i < n then (i + 0) MOD n else i) permutes {i | i < n} [2]
    by SIMP_TAC [ADD_CLAUSES; MOD_LT; COND_ID; PERMUTES_ID];
  !k.
      (\i. if i < n then (i + k) MOD n else i) permutes {i | i < n}
      ==> (\i. if i < n then (i + SUC k) MOD n else i) permutes
          {i | i < n} [3]
  proof
    let k be num;
    assume (\i. if i < n then (i + k) MOD n else i) permutes
           {i | i < n} [4];
    !m.
    (if m < n then SUC (m + k) MOD n else m) =
    (if (if m < n then (m + k) MOD n else m) < n
     then ((if m < n then (m + k) MOD n else m) + 1) MOD n
     else if m < n then (m + k) MOD n else m) [5]
    proof
      let m be num;
      n = 0
      ==> (if m < n then SUC (m + k) MOD n else m) =
          (if (if m < n then (m + k) MOD n else m) < n
           then ((if m < n then (m + k) MOD n else m) + 1) MOD n
           else if m < n then (m + k) MOD n else m) [6]
      proof
        assume n = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [CONJUNCT1 LT]),4,7;
      ~(n = 0)
      ==> (if m < n then SUC (m + k) MOD n else m) =
          (if (if m < n then (m + k) MOD n else m) < n
           then ((if m < n then (m + k) MOD n else m) + 1) MOD n
           else if m < n then (m + k) MOD n else m) [8]
      proof
        assume ~(n = 0) [9];
        m < n
        ==> (if m < n then SUC (m + k) MOD n else m) =
            (if (if m < n then (m + k) MOD n else m) < n
             then ((if m < n then (m + k) MOD n else m) + 1) MOD n
             else if m < n then (m + k) MOD n else m) [10]
        proof
          assume m < n [11];
          ((m + k) + 1) MOD n = ((m + k) MOD n + 1) MOD n [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [MOD_ADD_MOD; MOD_MOD_REFL]),4,9,11;
          SUC (m + k) MOD n = ((m + k) MOD n + 1) MOD n [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD1]),4,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MOD_LT_EQ]),4,9,11,13;
        ~(m < n)
        ==> (if m < n then SUC (m + k) MOD n else m) =
            (if (if m < n then (m + k) MOD n else m) < n
             then ((if m < n then (m + k) MOD n else m) + 1) MOD n
             else if m < n then (m + k) MOD n else m) [14]
        proof
          assume ~(m < n) [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MOD_LT_EQ]),4,9,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m:num < n")),4,9,10,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,8;
    !x.
    (if x < n then SUC (x + k) MOD n else x) =
    (if (if x < n then (x + k) MOD n else x) < n
     then ((if x < n then (x + k) MOD n else x) + 1) MOD n
     else if x < n then (x + k) MOD n else x) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),4,5;
    (\i. if i < n then SUC (i + k) MOD n else i) =
    (\i. if i < n then (i + 1) MOD n else i) o
    (\i. if i < n then (i + k) MOD n else i) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),4,16;
    (\i. if i < n then (i + k) MOD n else i) permutes {i | i < n} /\
    (\i. if i < n then (i + 1) MOD n else i) permutes {i | i < n} [18]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PERMUTES_CYCLIC]),4;
    (\i. if i < n then (i + 1) MOD n else i) o
    (\i. if i < n then (i + k) MOD n else i) permutes
    {i | i < n} [19]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PERMUTES_COMPOSE),4,18;
    (\i. if i < n then SUC (i + k) MOD n else i) permutes {i | i < n} [20] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\i. if i < n then SUC(i + k) MOD n else i) =\n    (\\i. if i < n then (i + 1) MOD n else i) o\n    (\\i. if i < n then (i + k) MOD n else i)")
  SUBST1_TAC),4,17,19;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ADD_CLAUSES; MOD_LT; COND_ID; PERMUTES_ID]),4,20;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let PERMUTATION_CYCLIC = Miz3_inline.prove
 (`!n. permutation (\i. if i < n then (i + 1) MOD n else i)`,
  ("@binding:Library/permutations.ml:1432:4:PERMUTATION_CYCLIC:0", {miz|forall n. permutation (\i. if i < n then (i + 1) MOD n else i)
proof
  let n be num;
  exists s.
      FINITE s /\ (\i. if i < n then (i + 1) MOD n else i) permutes s [sufficient]
  proof
    take {i | i < n};
  qed by ASM_REWRITE_TAC [PERMUTES_CYCLIC; FINITE_NUMSEG_LT];
qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient;
|miz}));;

let PERMUTATION_CYCLIC_N = Miz3_inline.prove
 (`!n k. permutation (\i. if i < n then (i + k) MOD n else i)`,
  ("@binding:Library/permutations.ml:1438:4:PERMUTATION_CYCLIC_N:0", {miz|forall n k. permutation (\i. if i < n then (i + k) MOD n else i)
proof
  let n k be num;
  exists s.
      FINITE s /\ (\i. if i < n then (i + k) MOD n else i) permutes s [sufficient]
  proof
    take {i | i < n};
  qed by ASM_REWRITE_TAC [PERMUTES_CYCLIC_N; FINITE_NUMSEG_LT];
qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient;
|miz}));;

let EVENPERM_CYCLIC = Miz3_inline.prove
 (`!n. evenperm(\i. if i < n then (i + 1) MOD n else i) <=> n = 0 \/ ODD n`,
  ("@binding:Library/permutations.ml:1444:4:EVENPERM_CYCLIC:0", {miz|!n.
    evenperm (\i. if i < n then (i + 1) MOD n else i) =
    (n = 0 \/ ODD n) [1]
proof
  evenperm (\i. if i < 0 then (i + 1) MOD 0 else i) = (0 = 0 \/ ODD 0) [2]
    by REWRITE_TAC [CONJUNCT1 LT; EVENPERM_ID; ODD];
  !n.
      evenperm (\i. if i < n then (i + 1) MOD n else i) =
      (n = 0 \/ ODD n)
      ==> evenperm (\i. if i < SUC n then (i + 1) MOD SUC n else i) =
          (SUC n = 0 \/ ODD (SUC n)) [3]
  proof
    let n be num;
    assume evenperm (\i. if i < n then (i + 1) MOD n else i) =
           (n = 0 \/ ODD n) [4];
    !m.
    (if m < SUC n then if m < n then m + 1 else (m + 1) - SUC n else m) =
    (if (if m < n then if m + 1 < n then m + 1 else (m + 1) - n else m) = 0
     then n
     else if (if m < n then if m + 1 < n then m + 1 else (m + 1) - n else m) =
       n
     then 0
     else if m < n then if m + 1 < n then m + 1 else (m + 1) - n else m) [5]
    proof
      let m be num;
      m + 1 < n
      ==> (if m < SUC n
           then if m < n then m + 1 else (m + 1) - SUC n
           else m) =
          (if (if m < n
               then if m + 1 < n then m + 1 else (m + 1) - n
               else m) =
              0
           then n
           else if (if m < n
                    then if m + 1 < n then m + 1 else (m + 1) - n
                    else m) =
                   n
                then 0
                else if m < n
                     then if m + 1 < n then m + 1 else (m + 1) - n
                     else m) [6]
      proof
        assume m + 1 < n [7];
        m + 1 =
        (if m + 1 = 0 then n else if m + 1 = n then 0 else m + 1) [8]
          by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "m + 1 < n ==> m < n /\\ m < SUC n")]),7,8;
      ~(m + 1 < n)
      ==> (if m < SUC n
           then if m < n then m + 1 else (m + 1) - SUC n
           else m) =
          (if (if m < n
               then if m + 1 < n then m + 1 else (m + 1) - n
               else m) =
              0
           then n
           else if (if m < n
                    then if m + 1 < n then m + 1 else (m + 1) - n
                    else m) =
                   n
                then 0
                else if m < n
                     then if m + 1 < n then m + 1 else (m + 1) - n
                     else m) [9]
      proof
        assume ~(m + 1 < n) [10];
        m < n
        ==> (if m < SUC n
             then if m < n then m + 1 else (m + 1) - SUC n
             else m) =
            (if (if m < n then (m + 1) - n else m) = 0
             then n
             else if (if m < n then (m + 1) - n else m) = n
                  then 0
                  else if m < n then (m + 1) - n else m) [11]
        proof
          assume m < n [12];
          m + 1 =
          (if (m + 1) - n = 0
           then n
           else if (m + 1) - n = n then 0 else (m + 1) - n) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "m < n ==> m < SUC n")]),10,12,13;
        ~(m < n)
        ==> (if m < SUC n
             then if m < n then m + 1 else (m + 1) - SUC n
             else m) =
            (if (if m < n then (m + 1) - n else m) = 0
             then n
             else if (if m < n then (m + 1) - n else m) = n
                  then 0
                  else if m < n then (m + 1) - n else m) [14]
        proof
          assume ~(m < n) [15];
          (if m < SUC n then (m + 1) - SUC n else m) =
          (if m = 0 then n else if m = n then 0 else m) [16]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "m < n ==> m < SUC n")]),10,15,16;
        (if m < SUC n
         then if m < n then m + 1 else (m + 1) - SUC n
         else m) =
        (if (if m < n then (m + 1) - n else m) = 0
         then n
         else if (if m < n then (m + 1) - n else m) = n
              then 0
              else if m < n then (m + 1) - n else m) [17]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m:num < n")),10,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "m + 1 < n ==> m < n /\\ m < SUC n")]),10,17;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m + 1 < n")),6,9;
    !x.
    (if x < SUC n then if x < n then x + 1 else (x + 1) - SUC n else x) =
    (if (if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) = 0
     then n
     else if (if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) =
       n
     then 0
     else if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) [18]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "m:num")),5;
    !x.
    (if x < SUC n
     then if x + 1 < SUC n then x + 1 else (x + 1) - SUC n
     else x) =
    (if (if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) = 0
     then n
     else if (if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) =
       n
     then 0
     else if x < n then if x + 1 < n then x + 1 else (x + 1) - n else x) [19]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "m + 1 < SUC n <=> m < n")]),18;
    (\i.
    if i < SUC n
     then if i + 1 < SUC n then i + 1 else (i + 1) - SUC n
     else i) =
    swap (0,n) o
    (\i. if i < n then if i + 1 < n then i + 1 else (i + 1) - n else i) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; swap]),4,19;
    (\i. if i < SUC n then (i + 1) MOD SUC n else i) =
    swap (0,n) o (\i. if i < n then (i + 1) MOD n else i) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MOD_CASES; ARITH_RULE (parse_term "x < n ==> x + 1 < 2 * n")]),4,20;
    ((0 = n) = (n = 0 \/ ODD n)) = ~ODD n [22]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [ODD]),4;
    (evenperm (swap (0,n)) = (n = 0 \/ ODD n)) = ~ODD n [23]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EVENPERM_SWAP]),4,22;
    evenperm (swap (0,n) o (\i. if i < n then (i + 1) MOD n else i)) = ~ODD n [24]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EVENPERM_COMPOSE; PERMUTATION_SWAP; PERMUTATION_CYCLIC]),4,23;
    evenperm (\i. if i < SUC n then (i + 1) MOD SUC n else i) = ~ODD n [25] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\i. if i < SUC n then (i + 1) MOD SUC n else i) =\n    (swap(0,n)) o (\\i. if i <  n then (i + 1) MOD n else i)")
  SUBST1_TAC),4,21,24;
    evenperm (\i. if i < SUC n then (i + 1) MOD SUC n else i) =
    (SUC n = 0 \/ ~ODD n) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC]),4,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJUNCT1 LT; EVENPERM_ID; ODD]),4,26;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVENPERM_CYCLIC_N = Miz3_inline.prove
 (`!n k. evenperm(\i. if i < n then (i + k) MOD n else i) <=>
         n = 0 \/ ODD n \/ EVEN k`,
  ("@binding:Library/permutations.ml:1467:4:EVENPERM_CYCLIC_N:0", {miz|!n k.
    evenperm (\i. if i < n then (i + k) MOD n else i) =
    (n = 0 \/ ODD n \/ EVEN k) [1]
proof
  let n be num;
  evenperm (\i. if i < n then (i + 0) MOD n else i) =
  (n = 0 \/ ODD n \/ EVEN 0) [2]
    by SIMP_TAC [ADD_CLAUSES; MOD_LT; COND_ID; EVENPERM_ID; ARITH];
  !k.
      evenperm (\i. if i < n then (i + k) MOD n else i) =
      (n = 0 \/ ODD n \/ EVEN k)
      ==> evenperm (\i. if i < n then (i + SUC k) MOD n else i) =
          (n = 0 \/ ODD n \/ EVEN (SUC k)) [3]
  proof
    let k be num;
    assume evenperm (\i. if i < n then (i + k) MOD n else i) =
           (n = 0 \/ ODD n \/ EVEN k) [4];
    !m.
    (if m < n then SUC (m + k) MOD n else m) =
    (if (if m < n then (m + k) MOD n else m) < n
     then ((if m < n then (m + k) MOD n else m) + 1) MOD n
     else if m < n then (m + k) MOD n else m) [5]
    proof
      let m be num;
      n = 0
      ==> (if m < n then SUC (m + k) MOD n else m) =
          (if (if m < n then (m + k) MOD n else m) < n
           then ((if m < n then (m + k) MOD n else m) + 1) MOD n
           else if m < n then (m + k) MOD n else m) [6]
      proof
        assume n = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [CONJUNCT1 LT]),4,7;
      ~(n = 0)
      ==> (if m < n then SUC (m + k) MOD n else m) =
          (if (if m < n then (m + k) MOD n else m) < n
           then ((if m < n then (m + k) MOD n else m) + 1) MOD n
           else if m < n then (m + k) MOD n else m) [8]
      proof
        assume ~(n = 0) [9];
        m < n
        ==> (if m < n then SUC (m + k) MOD n else m) =
            (if (if m < n then (m + k) MOD n else m) < n
             then ((if m < n then (m + k) MOD n else m) + 1) MOD n
             else if m < n then (m + k) MOD n else m) [10]
        proof
          assume m < n [11];
          ((m + k) + 1) MOD n = ((m + k) MOD n + 1) MOD n [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [MOD_ADD_MOD; MOD_MOD_REFL]),4,9,11;
          SUC (m + k) MOD n = ((m + k) MOD n + 1) MOD n [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD1]),4,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MOD_LT_EQ]),4,9,11,13;
        ~(m < n)
        ==> (if m < n then SUC (m + k) MOD n else m) =
            (if (if m < n then (m + k) MOD n else m) < n
             then ((if m < n then (m + k) MOD n else m) + 1) MOD n
             else if m < n then (m + k) MOD n else m) [14]
        proof
          assume ~(m < n) [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MOD_LT_EQ]),4,9,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m:num < n")),4,9,10,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6,8;
    !x.
    (if x < n then SUC (x + k) MOD n else x) =
    (if (if x < n then (x + k) MOD n else x) < n
     then ((if x < n then (x + k) MOD n else x) + 1) MOD n
     else if x < n then (x + k) MOD n else x) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),4,5;
    (\i. if i < n then SUC (i + k) MOD n else i) =
    (\i. if i < n then (i + 1) MOD n else i) o
    (\i. if i < n then (i + k) MOD n else i) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),4,16;
    n = 0
    ==> ((n = 0 \/ ODD n) = (n = 0 \/ ODD n \/ EVEN k)) =
    (n = 0 \/ ODD n \/ ODD k) [18]
    proof
      assume n = 0 [19];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,19;
    ~(n = 0)
    ==> ((n = 0 \/ ODD n) = (n = 0 \/ ODD n \/ EVEN k)) =
    (n = 0 \/ ODD n \/ ODD k) [20]
    proof
      assume ~(n = 0) [21];
      (ODD n = (ODD n \/ EVEN k)) = (ODD n \/ ODD k) [22]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [NOT_EVEN]),4,21;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,21,22;
    ((n = 0 \/ ODD n) = (n = 0 \/ ODD n \/ EVEN k)) = (n = 0 \/ ODD n \/ ODD k) [23]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,18,20;
    (evenperm (\i. if i < n then (i + 1) MOD n else i) =
    (n = 0 \/ ODD n \/ EVEN k)) =
    (n = 0 \/ ODD n \/ EVEN (SUC k)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EVENPERM_CYCLIC; EVEN; NOT_EVEN]),4,23;
    evenperm
    ((\i. if i < n then (i + 1) MOD n else i) o
    (\i. if i < n then (i + k) MOD n else i)) =
    (n = 0 \/ ODD n \/ EVEN (SUC k)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EVENPERM_COMPOSE; PERMUTATION_CYCLIC_N]),4,24;
    evenperm (\i. if i < n then SUC (i + k) MOD n else i) =
    (n = 0 \/ ODD n \/ EVEN (SUC k)) [26] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\i. if i < n then SUC(i + k) MOD n else i) =\n    (\\i. if i < n then (i + 1) MOD n else i) o\n    (\\i. if i < n then (i + k) MOD n else i)")
  SUBST1_TAC),4,17,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ADD_CLAUSES; MOD_LT; COND_ID; EVENPERM_ID; ARITH]),4,26;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let SIGN_CYCLIC = Miz3_inline.prove
 (`!n. sign(\i. if i < n then (i + 1) MOD n else i) = --(&1) pow (n - 1)`,
  ("@binding:Library/permutations.ml:1487:4:SIGN_CYCLIC:0", {miz|!n.
    sign (\i. if i < n then (i + 1) MOD n else i) =
    real_pow (real_neg (real_of_num 1)) (n - 1) [1]
proof
  let n be num;
  n = 1
  ==> (if n = 0 \/ ODD n
       then (real_of_num 1)
       else real_neg (real_of_num 1)) =
      (if n <= 1 \/ ODD n
       then (real_of_num 1)
       else real_neg (real_of_num 1)) [2]
  proof
    assume n = 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; ARITH]),3;
  ~(n = 1)
  ==> (if n = 0 \/ ODD n
       then (real_of_num 1)
       else real_neg (real_of_num 1)) =
      (if n <= 1 \/ ODD n
       then (real_of_num 1)
       else real_neg (real_of_num 1)) [4]
  proof
    assume ~(n = 1) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n <= 1 <=> n = 1 \\/ n = 0")]),5;
  (if n = 0 \/ ODD n then (real_of_num 1) else real_neg (real_of_num 1)) =
  (if n <= 1 \/ ODD n
   then (real_of_num 1)
   else real_neg (real_of_num 1)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,4;
  (if n = 0 \/ ODD n then (real_of_num 1) else real_neg (real_of_num 1)) =
  real_pow (real_neg (real_of_num 1)) (n - 1) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_NEG; REAL_POW_ONE; EVEN_SUB; ARITH; NOT_EVEN]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sign; EVENPERM_CYCLIC]),7;
|miz}));;

let SIGN_CYCLIC_N = Miz3_inline.prove
 (`!n k. sign(\i. if i < n then (i + k) MOD n else i) =
         --(&1) pow (k * (n - 1))`,
  ("@binding:Library/permutations.ml:1494:4:SIGN_CYCLIC_N:0", {miz|!n k.
    sign (\i. if i < n then (i + k) MOD n else i) =
    real_pow (real_neg (real_of_num 1)) (k * (n - 1)) [1]
proof
  !k n.
      sign (\i. if i < n then (i + k) MOD n else i) =
      real_pow (real_neg (real_of_num 1)) (k * (n - 1)) [2]
  proof
    let k n be num;
    n = 1
    ==> (if n = 0 \/ ODD n \/ EVEN k
     then (real_of_num 1)
     else real_neg (real_of_num 1)) =
    (if EVEN k \/ n <= 1 \/ ODD n
     then (real_of_num 1)
     else real_neg (real_of_num 1)) [3]
    proof
      assume n = 1 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; ARITH]),4;
    ~(n = 1)
    ==> (if n = 0 \/ ODD n \/ EVEN k
     then (real_of_num 1)
     else real_neg (real_of_num 1)) =
    (if EVEN k \/ n <= 1 \/ ODD n
     then (real_of_num 1)
     else real_neg (real_of_num 1)) [5]
    proof
      assume ~(n = 1) [6];
      (if n = 0 \/ ODD n \/ EVEN k
       then (real_of_num 1)
       else real_neg (real_of_num 1)) =
      (if EVEN k \/ n = 0 \/ ODD n
       then (real_of_num 1)
       else real_neg (real_of_num 1)) [7]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n <= 1 <=> n = 1 \\/ n = 0")]),6,7;
    (if n = 0 \/ ODD n \/ EVEN k
     then (real_of_num 1)
     else real_neg (real_of_num 1)) =
    (if EVEN k \/ n <= 1 \/ ODD n
     then (real_of_num 1)
     else real_neg (real_of_num 1)) [8]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 1")),3,5;
    (if n = 0 \/ ODD n \/ EVEN k
     then (real_of_num 1)
     else real_neg (real_of_num 1)) =
    real_pow (real_neg (real_of_num 1)) (k * (n - 1)) [9] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_POW_NEG; REAL_POW_ONE; EVEN_MULT; EVEN_SUB; ARITH; NOT_EVEN]),8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sign; EVENPERM_CYCLIC_N]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion for `{p | p permutes s}` where s is a set enumeration.         *)
(* ------------------------------------------------------------------------- *)

let PERMSET_CONV =
  let pth_empty = Miz3_inline.prove
   (`{p | p permutes {}} = {I}`,
    ("@binding:Library/permutations.ml:1509:18:__miz3_local_65403:0", {miz|{(p :?172604->?172604) | (p :?172604->?172604) permutes {}} = {I} by (REWRITE_TAC [PERMUTES_EMPTY] THEN SET_TAC []);
|miz}))
  and pth_cross = SET_RULE
    `IMAGE f {x,y | x IN {} /\ y IN t} = {} /\
     IMAGE f {x,y | x IN (a INSERT s) /\ y IN t} =
     (IMAGE (\y. f(a,y)) t) UNION (IMAGE f {x,y | x IN s /\ y IN t})`
  and pth_union = SET_RULE
    `{} UNION t = t /\
     (x INSERT s) UNION t = x INSERT (s UNION t)` in
  let rec PERMSET_CONV tm =
   (GEN_REWRITE_CONV I [pth_empty] ORELSEC
    (GEN_REWRITE_CONV I [PERMUTES_INSERT] THENC
     ONCE_DEPTH_CONV PERMSET_CONV THENC
     REWRITE_CONV[pth_cross] THENC
     REWRITE_CONV[IMAGE_CLAUSES] THENC
     REWRITE_CONV[pth_union] THENC
    REWRITE_CONV[SWAP_REFL; I_O_ID])) tm in
  PERMSET_CONV;;

(* ------------------------------------------------------------------------- *)
(* Sum over a set of permutations (could generalize to iteration).           *)
(* ------------------------------------------------------------------------- *)

let SUM_OVER_PERMUTATIONS_INSERT = Miz3_inline.prove
 (`!f a s. FINITE s /\ ~(a IN s)
           ==> sum {p:A->A | p permutes (a INSERT s)} f =
               sum (a INSERT s)
                   (\b. sum {p | p permutes s} (\q. f(swap(a,b) o q)))`,
  ("@binding:Library/permutations.ml:1533:4:SUM_OVER_PERMUTATIONS_INSERT:0", {miz|!(f:(A->A)->real) a s. (FINITE s /\ ~(a IN s)
==> sum {p | p permutes a INSERT s} f =
    sum (a INSERT s)
    (\b. sum {p | p permutes s} (\q. f (swap (a,b) o q))))
proof
  let f be (A->A)->real;
  let a be A;
  let s be A->bool;
  assume FINITE s /\ ~(a IN s) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  ~(a IN s) [part2] by MESON_TAC, hyp;
  now [sufficient7]
    let b c be A;
    let p q be A->A;
    thus (b IN a INSERT s /\ p permutes s) /\
    (c IN a INSERT s /\ q permutes s) /\
    swap (a,b) o p = swap (a,c) o q
    ==> b,p = c,q
    proof
      assume (b IN a INSERT s /\ p permutes s) /\
      (c IN a INSERT s /\ q permutes s) /\
      swap (a,b) o p = swap (a,c) o q [hyp2];
      b IN a INSERT s [part3] by MESON_TAC, hyp2;
      p permutes s [part4] by MESON_TAC, hyp2;
      c IN a INSERT s [part5] by MESON_TAC, hyp2;
      q permutes s [part6] by MESON_TAC, hyp2;
      swap (a,b) o p = swap (a,c) o q [part7] by MESON_TAC, hyp2;
      b = c /\ (b = c ==> p = q) [sufficient9]
      proof
        thus b = c
        proof
          (swap (a,b) o p) a = (swap (a,c) o q) a ==> b = c [sufficient12] by (REWRITE_TAC [o_THM; swap] THEN ASM_MESON_TAC [permutes]), part, part2, part3, part4, part5, part6;
        qed by FIRST_X_ASSUM ((o) MP_TAC (C AP_THM `a:A`)), part, part2, part3, part4, part5, part6, part7, sufficient12;
        thus b = c ==> p = q
        proof
          now [sufficient10]
            assume swap (a,c) o p = swap (a,c) o q [hyp3];
            thus p = q
            proof
              (\p. swap (a,c) o p) (swap (a,c) o p) =
              (\p. swap (a,c) o p) (swap (a,c) o q) [fact] by AP_TERM `(\p:A->A. swap(a:A,c) o p)`, hyp3;
              (\p. swap (a,c) o p) (swap (a,c) o p) =
              (\p. swap (a,c) o p) (swap (a,c) o q)
              ==> p = q [sufficient11] by REWRITE_TAC [o_ASSOC; SWAP_IDEMPOTENT; I_O_ID];
            qed by MATCH_MP_TAC, sufficient11, fact;
          end;
        qed by DISCH_THEN SUBST_ALL_TAC, part, part2, part3, part4, part5, part6, part7, sufficient10;
      end;
      b = c /\ p = q [sufficient8] by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient9;
    qed by REWRITE_TAC [PAIR_EQ], sufficient8;
  end;
  forall p1 p2 p1' p2'.
      (p1 IN a INSERT s /\ p2 permutes s) /\
      (p1' IN a INSERT s /\ p2' permutes s) /\
      swap (a,p1) o p2 = swap (a,p1') o p2'
      ==> p1,p2 = p1',p2' [sufficient6] by MAP_EVERY X_GEN_TAC
    [`b:A`;
    `p:A->A`;
    `c:A`;
    `q:A->A`], part, part2, sufficient7;
  forall p1 p2 p1' p2'.
      (p1 IN a INSERT s /\ p2 IN {p | p permutes s}) /\
      (p1' IN a INSERT s /\ p2' IN {p | p permutes s}) /\
      swap (a,p1) o p2 = swap (a,p1') o p2'
      ==> p1,p2 = p1',p2' [sufficient5] by REWRITE_TAC [IN_ELIM_THM], sufficient6;
  forall x y.
      x IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
      y IN {b,p | b IN a INSERT s /\ p IN {p | p permutes s}} /\
      (\(b,p). swap (a,b) o p) x = (\(b,p). swap (a,b) o p) y
      ==> x = y [sufficient4] by REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient5;
  sum
  (IMAGE (\(b,p). swap (a,b) o p)
  {b,p | b IN a INSERT s /\ p IN {p | p permutes s}})
  f =
  sum {b,j | b IN a INSERT s /\ j IN {p | p permutes s}}
  (f o (\(b,j). swap (a,b) o j)) [sufficient3] by MATCH_MP_TAC SUM_IMAGE, sufficient4;
  sum
  (IMAGE (\(b,p). swap (a,b) o p)
  {b,p | b IN a INSERT s /\ p IN {p | p permutes s}})
  f =
  sum {b,j | b IN a INSERT s /\ j IN {p | p permutes s}}
  (\(b,j). f (swap (a,b) o j)) [sufficient2] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(\\\\(b,p). f (swap (a,b) o p)) = f o (\\\\(b,p). swap(a,b) o p)\"),\n      (REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM; o_THM])) in\nREWRITE_TAC [lemma]", part, part2, sufficient3;
  sum
  (IMAGE (\(b,p). swap (a,b) o p)
  {b,p | b IN a INSERT s /\ p IN {p | p permutes s}})
  f =
  sum (a INSERT s) (\b. sum {p | p permutes s} (\q. f (swap (a,b) o q))) [sufficient] by ASM_SIMP_TAC [FINITE_PERMUTATIONS; FINITE_INSERT; SUM_SUM_PRODUCT], part, part2, sufficient2;
qed by REWRITE_TAC [PERMUTES_INSERT], sufficient;
|miz}));;

let SUM_OVER_PERMUTATIONS_NUMSEG = Miz3_inline.prove
 (`!f m n. m <= n
           ==> sum {p | p permutes (m..n)} f =
               sum(m..n) (\i. sum {p | p permutes (m+1..n)}
                                  (\q. f(swap(m,i) o q)))`,
  ("@binding:Library/permutations.ml:1555:4:SUM_OVER_PERMUTATIONS_NUMSEG:0", {miz|forall f m n.
    m <= n
    ==> sum {p | p permutes m..n} f =
        sum (m..n)
        (\i. sum {p | p permutes m + 1..n} (\q. f (swap (m,i) o q)))
proof
  let f be (num->num)->real;
  let m n be num;
  assume m <= n [hyp];
  FINITE (m + 1..n) /\ ~(m IN m + 1..n) [sufficient2] by (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC), hyp;
  sum {p | p permutes m INSERT (m + 1..n)} f =
  sum (m INSERT (m + 1..n))
  (\i. sum {p | p permutes m + 1..n} (\q. f (swap (m,i) o q))) [sufficient] by MATCH_MP_TAC SUM_OVER_PERMUTATIONS_INSERT, sufficient2;
qed by ASM_SIMP_TAC [GSYM NUMSEG_LREC], hyp, sufficient;
|miz}));;
