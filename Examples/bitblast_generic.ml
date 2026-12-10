(* ========================================================================= *)
(* Examples of automata-based generic bitblasting                            *)
(* ========================================================================= *)

needs "Library/word_automata.ml";;

(* ------------------------------------------------------------------------- *)
(* Misc examples, many originating in LLVM optimization.                     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:11:0:__miz3_expression_11_0:0" {miz|!(z:(N)word) (c:(N)word).
    (word_and:(N)word->(N)word->(N)word) (c:(N)word)
    ((word:num->(N)word) 1) =
    (word:num->(N)word) 0
    ==> (word_xor:(N)word->(N)word->(N)word)
        ((word_and:(N)word->(N)word->(N)word) (z:(N)word) (c:(N)word))
        ((word_or:(N)word->(N)word->(N)word) (c:(N)word)
        ((word:num->(N)word) 1)) =
        (word_neg:(N)word->(N)word)
        ((word_or:(N)word->(N)word->(N)word) (z:(N)word)
        ((word_not:(N)word->(N)word) (c:(N)word))) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(z:(N)word) (c:(N)word).\n    word_and c (word 1) = word 0\n    ==> word_xor (word_and z c) (word_or c (word 1)) =\n        word_neg (word_or z (word_not c))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:17:0:__miz3_expression_17_0:0" {miz|!(z:(N)word) (c:(N)word).
    ((word_xor:(N)word->(N)word->(N)word)
     ((word_and:(N)word->(N)word->(N)word) (z:(N)word) (c:(N)word))
     ((word_or:(N)word->(N)word->(N)word) (c:(N)word)
     ((word:num->(N)word) 1)) =
     (word_neg:(N)word->(N)word)
     ((word_or:(N)word->(N)word->(N)word) (z:(N)word)
     ((word_not:(N)word->(N)word) (c:(N)word)))) =
    (word_and:(N)word->(N)word->(N)word) (c:(N)word)
    ((word:num->(N)word) 1) =
    (word:num->(N)word) 0 [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(z:(N)word) (c:(N)word).\n        word_xor (word_and z c) (word_or c (word 1)) =\n        word_neg (word_or z (word_not c)) <=>\n        word_and c (word 1) = word 0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:23:0:__miz3_expression_23_0:0" {miz|!(z:(N)word) (c:(N)word).
    (word_add:(N)word->(N)word->(N)word)
    ((word_xor:(N)word->(N)word->(N)word)
     ((word_or:(N)word->(N)word->(N)word) (z:(N)word)
     ((word_not:(N)word->(N)word) (c:(N)word)))
    (c:(N)word))
    ((word:num->(N)word) 1) =
    (word_neg:(N)word->(N)word)
    ((word_and:(N)word->(N)word->(N)word) (z:(N)word) (c:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(z:(N)word) (c:(N)word).\n    (word_add (word_xor (word_or z (word_not c)) c) (word 1)) =\n    (word_neg (word_and z c))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:28:0:__miz3_expression_28_0:0" {miz|!(z:(N)word) (c:(N)word).
    (word_add:(N)word->(N)word->(N)word)
    ((word_xor:(N)word->(N)word->(N)word)
     ((word_and:(N)word->(N)word->(N)word) (z:(N)word) (c:(N)word))
    (c:(N)word))
    ((word:num->(N)word) 1) =
    (word_neg:(N)word->(N)word)
    ((word_or:(N)word->(N)word->(N)word) (z:(N)word)
    ((word_not:(N)word->(N)word) (c:(N)word))) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(z:(N)word) (c:(N)word).\n    word_add (word_xor (word_and z c) c) (word 1) =\n    word_neg (word_or z (word_not c))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:33:0:__miz3_expression_33_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_add:(N)word->(N)word->(N)word)
    ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
    ((word:num->(N)word) 1))
    ((word_not:(N)word->(N)word) (y:(N)word)) =
    (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(x:(N)word) (y:(N)word).\n    word_add (word_add x (word 1)) (word_not y) =\n    word_sub x y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:38:0:__miz3_expression_38_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_add:(N)word->(N)word->(N)word)
    ((word_not:(N)word->(N)word) (x:(N)word))
    ((word_not:(N)word->(N)word) (y:(N)word)) =
    (word_sub:(N)word->(N)word->(N)word)
    ((word_sub:(N)word->(N)word->(N)word) ((word:num->(N)word) 0)
    ((word:num->(N)word) 2))
    ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(x:(N) word) (y:(N)word).\n    word_add (word_not x) (word_not y) =\n    word_sub (word_sub (word 0) (word 2)) (word_add x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:43:0:__miz3_expression_43_0:0" {miz|!(x:(N)word) (c1:(N)word) (c2:(N)word).
    (c2:(N)word) = (word_neg:(N)word->(N)word) (c1:(N)word)
    ==> (word_add:(N)word->(N)word->(N)word)
        ((word_or:(N)word->(N)word->(N)word) (x:(N)word) (c2:(N)word))
        (c1:(N)word) =
        (word_xor:(N)word->(N)word->(N)word)
        ((word_or:(N)word->(N)word->(N)word) (x:(N)word) (c2:(N)word))
        (c2:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(x:(N)word) (c1:(N)word) (c2:(N)word).\n  (c2 = (word_neg c1))\n  ==> (word_add (word_or x (c2)) (c1)) = (word_xor (word_or x (c2)) (c2))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:48:0:__miz3_expression_48_0:0" {miz|!(x:(N)word) (c1:(N)word) (c2:(N)word).
    (word_and:(N)word->(N)word->(N)word) (c2:(N)word)
    ((word_sub:(N)word->(N)word->(N)word) (c2:(N)word)
    ((word:num->(N)word) 1)) =
    (word:num->(N)word) 0 /\
    (word_and:(N)word->(N)word->(N)word) (c1:(N)word)
    ((word_sub:(N)word->(N)word->(N)word) (c2:(N)word)
    ((word:num->(N)word) 1)) =
    (word:num->(N)word) 0 /\
    ~((word_and:(N)word->(N)word->(N)word) (c1:(N)word) (c2:(N)word) =
      (word:num->(N)word) 0)
    ==> (word_and:(N)word->(N)word->(N)word)
        ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (c1:(N)word))
        (c2:(N)word) =
        (word_xor:(N)word->(N)word->(N)word)
        ((word_and:(N)word->(N)word->(N)word) (x:(N)word) (c2:(N)word))
        (c2:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!(x:N word) c1 c2.\n    word_and c2 (word_sub c2 (word 1)) = word 0 /\\\n    word_and c1 (word_sub c2 (word 1)) = word 0 /\\\n    ~(word_and c1 c2 = word 0)\n    ==> word_and (word_add x c1) c2 = word_xor (word_and x c2) c2"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:55:0:__miz3_expression_55_0:0" {miz|!(x:(N)word).
    (word_and:(N)word->(N)word->(N)word)
    ((word_not:(N)word->(N)word) (x:(N)word))
    ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
    ((word:num->(N)word) 1)) =
    (word_not:(N)word->(N)word)
    ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_neg:(N)word->(N)word) (x:(N)word))) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word.\n     word_and (word_not x) (word_sub x (word 1)) =\n     word_not (word_or x (word_neg x))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:60:0:__miz3_expression_60_0:0" {miz|!(x:(N)word).
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
     ((word_not:(N)word->(N)word) ((word:num->(N)word) 1)) =
     (word:num->(N)word) 0) =
    ((x:(N)word) = (word:num->(N)word) 0 \/
     (x:(N)word) = (word:num->(N)word) 1) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_and x (word_not(word 1)) = word 0 <=>\n             x = word 0 \\/ x = word 1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:64:0:__miz3_expression_64_0:0" {miz|parameter x y be (S)word;
(word_xor:(S)word->(S)word->(S)word) (x:(S)word) (y:(S)word) =
(word_sub:(S)word->(S)word->(S)word)
((word_or:(S)word->(S)word->(S)word) (x:(S)word) (y:(S)word))
((word_and:(S)word->(S)word->(S)word) (x:(S)word) (y:(S)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term "word_xor x y:S word  = word_sub (word_or x y) (word_and x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:67:0:__miz3_expression_67_0:0" {miz|parameter x y be (M)word;
(word_add:(M)word->(M)word->(M)word) (x:(M)word) (y:(M)word) =
(word_sub:(M)word->(M)word->(M)word)
((word_shl:(M)word->num->(M)word)
 ((word_or:(M)word->(M)word->(M)word) (x:(M)word) (y:(M)word))
1)
((word_xor:(M)word->(M)word->(M)word) (x:(M)word) (y:(M)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "word_add x y:M word = word_sub (word_shl (word_or x y) 1) (word_xor x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:70:0:__miz3_expression_70_0:0" {miz|!(x:(R)word).
    ((word_and:(R)word->(R)word->(R)word) (x:(R)word)
     ((word_sub:(R)word->(R)word->(R)word) (x:(R)word)
     ((word:num->(R)word) 1)) =
     (word:num->(R)word) 0 /\
     (word_and:(R)word->(R)word->(R)word) (x:(R)word)
     ((word_not:(R)word->(R)word) ((word:num->(R)word) 1)) =
     (word:num->(R)word) 0) =
    ((x:(R)word) = (word:num->(R)word) 0 \/
     (x:(R)word) = (word:num->(R)word) 1) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:R word. word_and x (word_sub x (word 1)) = word 0 /\\\n              word_and x (word_not(word 1)) = word 0\n              <=> x = word 0 \\/ x = word 1"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Characterizing the top bit                                                *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:79:0:__miz3_expression_79_0:0" {miz|!(b:(N)word) (x:(N)word).
    ~((b:(N)word) = (word:num->(N)word) 0) /\
    (word_shl:(N)word->num->(N)word) (b:(N)word) 1 =
    (word:num->(N)word) 0
    ==> ~((x:(N)word) = (word:num->(N)word) 0) =
        (word_and:(N)word->(N)word->(N)word) (b:(N)word)
        ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
        ((word_neg:(N)word->(N)word) (x:(N)word))) =
        (b:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!b x:N word. ~(b = word 0) /\\ word_shl b 1 = word 0\n                ==> (~(x = word 0) <=>\n                     word_and b (word_or x (word_neg x)) = b)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:84:0:__miz3_expression_84_0:0" {miz|!(b:(N)word) (x:(N)word).
    ~((b:(N)word) = (word:num->(N)word) 0) /\
    (word_shl:(N)word->num->(N)word) (b:(N)word) 1 =
    (word:num->(N)word) 0
    ==> ((x:(N)word) = (word:num->(N)word) 0) =
        (word_and:(N)word->(N)word->(N)word) (b:(N)word)
        ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
        ((word_neg:(N)word->(N)word) (x:(N)word))) =
        (word:num->(N)word) 0 [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!b x:N word. ~(b = word 0) /\\ word_shl b 1 = word 0\n                ==> (x = word 0 <=>\n                     word_and b (word_or x (word_neg x)) = word 0)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:89:0:__miz3_expression_89_0:0" {miz|!(b:(N)word) (c:(N)word).
    ~((b:(N)word) = (word:num->(N)word) 0) /\
    (word_shl:(N)word->num->(N)word) (b:(N)word) 1 =
    (word:num->(N)word) 0 /\
    (word_add:(N)word->(N)word->(N)word) (c:(N)word)
    ((word:num->(N)word) 1) =
    (word_not:(N)word->(N)word) (c:(N)word) /\
    ~((c:(N)word) =
      (word_not:(N)word->(N)word) ((word:num->(N)word) 0))
    ==> (b:(N)word) = (word_not:(N)word->(N)word) (c:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!b c:N word. ~(b = word 0) /\\ word_shl b 1 = word 0 /\\\n               word_add c (word 1) = word_not c /\\ ~(c = word_not(word 0))\n               ==> b = word_not c"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Sign swaps.                                                               *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:98:0:__miz3_expression_98_0:0" {miz|parameter b be (N)word;
!(m:(N)word) (x:(N)word).
    (m:(N)word) =
    (word_neg:(N)word->(N)word)
    ((word_and:(N)word->(N)word->(N)word) (b:(N)word)
    ((word:num->(N)word) 1))
    ==> (word_sub:(N)word->(N)word->(N)word)
        ((word_xor:(N)word->(N)word->(N)word) (x:(N)word) (m:(N)word))
        (m:(N)word) =
        (word_xor:(N)word->(N)word->(N)word)
        ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (m:(N)word))
        (m:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!m x:N word. m = word_neg(word_and b (word 1))\n               ==> word_sub (word_xor x m) m = word_xor (word_add x m) m"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Trivial example with multiple shifts.                                     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:106:0:__miz3_expression_106_0:0" {miz|!(x:(N)word).
    (word_and:(N)word->(N)word->(N)word) ((word:num->(N)word) 3)
    ((word_shl:(N)word->num->(N)word) (x:(N)word) 2) =
    (word:num->(N)word) 0 [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term "!x:N word. word_and (word 3) (word_shl x 2) = word 0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Trivial example with constant multiplication.                             *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:113:0:__miz3_expression_113_0:0" {miz|!(x:(N)word).
    (word_and:(N)word->(N)word->(N)word) ((word:num->(N)word) 3)
    ((word_mul:(N)word->(N)word->(N)word) ((word:num->(N)word) 5)
    (x:(N)word)) =
    (word_and:(N)word->(N)word->(N)word) (x:(N)word)
    ((word:num->(N)word) 3) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_and (word 3) (word_mul (word 5) x) =\n              word_and x (word 3)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Simple examples with right shifts.                                        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:121:0:__miz3_expression_121_0:0" {miz|!(x:(R)word) (y:(R)word).
    ((word_xor:(R)word->(R)word->(R)word) (x:(R)word)
     ((word_ushr:(R)word->num->(R)word) (x:(R)word) 1) =
     (word_xor:(R)word->(R)word->(R)word) (y:(R)word)
     ((word_ushr:(R)word->num->(R)word) (y:(R)word) 1)) =
    (x:(R)word) =
    (y:(R)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:R word. word_xor x (word_ushr x 1) = word_xor y (word_ushr y 1) <=>\n               x = y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:125:0:__miz3_expression_125_0:0" {miz|!(x:(M)word).
    (word_and:(M)word->(M)word->(M)word)
    ((word_xor:(M)word->(M)word->(M)word)
     ((word_add:(M)word->(M)word->(M)word)
      ((word_ushr:(M)word->num->(M)word) (x:(M)word) 2)
     ((word_ushr:(M)word->num->(M)word) (x:(M)word) 2))
    ((word_ushr:(M)word->num->(M)word) (x:(M)word) 1))
    ((word_not:(M)word->(M)word) ((word:num->(M)word) 1)) =
    (word:num->(M)word) 0 [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:M word. word_and (word_xor (word_add (word_ushr x 2) (word_ushr x 2))\n                                (word_ushr x 1))\n                      (word_not(word 1)) = word 0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Two versions of non-overflowing average                                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:134:0:__miz3_expression_134_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_add:(N)word->(N)word->(N)word)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    ((word_ushr:(N)word->num->(N)word)
     ((word_xor:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    1) =
    (word_add:(N)word->(N)word->(N)word)
    ((word_add:(N)word->(N)word->(N)word)
     ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1)
    ((word_ushr:(N)word->num->(N)word) (y:(N)word) 1))
    ((word_and:(N)word->(N)word->(N)word) ((word:num->(N)word) 1)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word. word_add (word_and x y) (word_ushr (word_xor x y) 1) =\n               word_add (word_add (word_ushr x 1) (word_ushr y 1))\n                        (word_and (word 1) (word_and x y))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Trivial things with orderings.                                            *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:143:0:__miz3_expression_143_0:0" {miz|!(x:(N)word) (y:(N)word) (z:(N)word).
    (word_ule:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) /\
    (word_ule:(N)word->(N)word->bool) (y:(N)word) (z:(N)word)
    ==> (word_ule:(N)word->(N)word->bool) (x:(N)word) (z:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y z:N word.\n        word_ule x y /\\ word_ule y z ==> word_ule x z"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:147:0:__miz3_expression_147_0:0" {miz|!(x:(N)word) (y:(N)word) (z:(N)word).
    (word_ule:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) /\
    (word_ult:(N)word->(N)word->bool) (y:(N)word) (z:(N)word)
    ==> (word_ugt:(N)word->(N)word->bool) (z:(N)word) (x:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y z:N word.\n        word_ule x y /\\ word_ult y z ==> word_ugt z x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:151:0:__miz3_expression_151_0:0" {miz|!(x:(N)word) (y:(N)word) (z:(N)word).
    (word_ile:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) /\
    (word_ile:(N)word->(N)word->bool) (y:(N)word) (z:(N)word)
    ==> (word_ile:(N)word->(N)word->bool) (x:(N)word) (z:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y z:N word.\n        word_ile x y /\\ word_ile y z ==> word_ile x z"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:155:0:__miz3_expression_155_0:0" {miz|!(x:(N)word) (y:(N)word) (z:(N)word).
    (word_ile:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) /\
    (word_ilt:(N)word->(N)word->bool) (y:(N)word) (z:(N)word)
    ==> (word_igt:(N)word->(N)word->bool) (z:(N)word) (x:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y z:N word.\n        word_ile x y /\\ word_ilt y z ==> word_igt z x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:159:0:__miz3_expression_159_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_ushr:(N)word->num->(N)word)
    ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
    1 =
    (x:(N)word) /\
    (word_ushr:(N)word->num->(N)word)
    ((word_shl:(N)word->num->(N)word) (y:(N)word) 1)
    1 =
    (y:(N)word)
    ==> (word_ule:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) =
        (word_ile:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word.\n        word_ushr (word_shl x 1) 1 = x /\\\n        word_ushr (word_shl y 1) 1 = y\n        ==> (word_ule x y <=> word_ile x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:165:0:__miz3_expression_165_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_ule:(N)word->(N)word->bool)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    (x:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE (parse_term "!x y:N word. word_ule (word_and x y) x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:168:0:__miz3_expression_168_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_ule:(N)word->(N)word->bool)
    ((word_xor:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    ((word_or:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term "!x y:N word. word_ule (word_xor x y) (word_or x y)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Random things from Hacker's Delight.                                      *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:175:0:__miz3_expression_175_0:0" {miz|!(x:(N)word).
    (word_not:(N)word->(N)word)
    ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_neg:(N)word->(N)word) (x:(N)word))) =
    (word_sub:(N)word->(N)word->(N)word)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_neg:(N)word->(N)word) (x:(N)word)))
    ((word:num->(N)word) 1) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_not(word_or x (word_neg x)) =\n             word_sub (word_and x (word_neg x)) (word 1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:179:0:__miz3_expression_179_0:0" {miz|!(x:(N)word).
    (word_and:(N)word->(N)word->(N)word)
    ((word_add:(N)word->(N)word->(N)word)
     ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
     ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
     ((word:num->(N)word) 1)))
    ((word:num->(N)word) 1))
    (x:(N)word) =
    (word_and:(N)word->(N)word->(N)word)
    ((word_add:(N)word->(N)word->(N)word)
     ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
     ((word_neg:(N)word->(N)word) (x:(N)word)))
    (x:(N)word))
    (x:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_and (word_add (word_or x (word_sub x (word 1))) (word 1)) x =\n             word_and (word_add (word_and x (word_neg x)) x) x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:183:0:__miz3_expression_183_0:0" {miz|parameter y be (N)word;
!(x:(N)word).
    (word_not:(N)word->(N)word)
    ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) =
    (word_sub:(N)word->(N)word->(N)word)
    ((word_not:(N)word->(N)word) (x:(N)word))
    (y:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term "!x:N word. word_not(word_add x y) = word_sub (word_not x) y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:186:0:__miz3_expression_186_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_or:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
    (word_add:(N)word->(N)word->(N)word)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_not:(N)word->(N)word) (y:(N)word)))
    (y:(N)word) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word. word_or x y = word_add (word_and x (word_not y)) y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:189:0:__miz3_expression_189_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
    (word_sub:(N)word->(N)word->(N)word)
    ((word_mul:(N)word->(N)word->(N)word) ((word:num->(N)word) 2)
    ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_not:(N)word->(N)word) (y:(N)word))))
    ((word_xor:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word. word_sub x y =\n               word_sub (word_mul (word 2) (word_and x (word_not y)))\n                        (word_xor x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:194:0:__miz3_expression_194_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_ilt:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) =
    ~((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
      ((word_sub:(N)word->(N)word->(N)word)
       ((word_sub:(N)word->(N)word->(N)word)
        ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1)
       ((word_ishr:(N)word->num->(N)word) (y:(N)word) 1))
      ((word_and:(N)word->(N)word->(N)word)
       ((word_and:(N)word->(N)word->(N)word)
        ((word_not:(N)word->(N)word) (x:(N)word))
       (y:(N)word))
      ((word:num->(N)word) 1))) =
      (word:num->(N)word) 0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word.\n        word_ilt x y <=>\n        ~(word_and word_INT_MIN\n           (word_sub (word_sub (word_ishr x 1) (word_ishr y 1))\n                     (word_and (word_and (word_not x) y) (word 1))) =\n          word 0)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:202:0:__miz3_expression_202_0:0" {miz|!(x:(N)word) (y:(N)word).
    (word_ult:(N)word->(N)word->bool) (x:(N)word) (y:(N)word) =
    ~((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
      ((word_sub:(N)word->(N)word->(N)word)
       ((word_sub:(N)word->(N)word->(N)word)
        ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1)
       ((word_ushr:(N)word->num->(N)word) (y:(N)word) 1))
      ((word_and:(N)word->(N)word->(N)word)
       ((word_and:(N)word->(N)word->(N)word)
        ((word_not:(N)word->(N)word) (x:(N)word))
       (y:(N)word))
      ((word:num->(N)word) 1))) =
      (word:num->(N)word) 0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word.\n        word_ult x y <=>\n        ~(word_and word_INT_MIN\n           (word_sub (word_sub (word_ushr x 1) (word_ushr y 1))\n                     (word_and (word_and (word_not x) y) (word 1))) =\n          word 0)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:210:0:__miz3_expression_210_0:0" {miz|!(x:(N)word).
    ~((x:(N)word) = (word:num->(N)word) 0) =
    (int_lt:int->int->bool)
    ((ival:(N)word->int)
    ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_neg:(N)word->(N)word) (x:(N)word))))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. ~(x = word 0) <=> ival(word_or x (word_neg x)) < &0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:213:0:__miz3_expression_213_0:0" {miz|!(x:(N)word) (y:(N)word).
    ((x:(N)word) = (y:(N)word)) =
    (int_ge:int->int->bool)
    ((ival:(N)word->int)
    ((word_or:(N)word->(N)word->(N)word)
     ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    ((word_sub:(N)word->(N)word->(N)word) (y:(N)word) (x:(N)word))))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x y:N word. x = y <=> ival(word_or (word_sub x y) (word_sub y x)) >= &0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:216:0:__miz3_expression_216_0:0" {miz|!(x:(N)word).
    (word_igt:(N)word->(N)word->bool) (x:(N)word)
    ((word:num->(N)word) 0) =
    (int_lt:int->int->bool)
    ((ival:(N)word->int)
    ((word_sub:(N)word->(N)word->(N)word)
     ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1)
    (x:(N)word)))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_igt x (word 0) <=>\n             ival (word_sub (word_ishr x 1) x) < &0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:220:0:__miz3_expression_220_0:0" {miz|!(x:(N)word).
    (word_igt:(N)word->(N)word->bool) (x:(N)word)
    ((word:num->(N)word) 0) =
    (int_lt:int->int->bool)
    ((ival:(N)word->int)
    ((word_and:(N)word->(N)word->(N)word)
     ((word_neg:(N)word->(N)word) (x:(N)word))
    ((word_not:(N)word->(N)word) (x:(N)word))))
    ((int_of_num:num->int)0) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!x:N word. word_igt x (word 0) <=>\n             ival (word_and (word_neg x) (word_not x)) < &0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Bounds checking.                                                          *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:228:0:__miz3_expression_228_0:0" {miz|!(a:(N)word) (b:(N)word) (x:(N)word).
    (word_ile:(N)word->(N)word->bool) (a:(N)word) (b:(N)word)
    ==> ((word_ile:(N)word->(N)word->bool) (a:(N)word) (x:(N)word) /\
         (word_ile:(N)word->(N)word->bool) (x:(N)word) (b:(N)word)) =
        (word_ule:(N)word->(N)word->bool)
        ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (a:(N)word))
        ((word_sub:(N)word->(N)word->(N)word) (b:(N)word) (a:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!a b x:N word.\n        word_ile a b\n        ==> (word_ile a x /\\ word_ile x b <=>\n             word_ule (word_sub x a) (word_sub b a))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:234:0:__miz3_expression_234_0:0" {miz|!(a:(N)word) (b:(N)word) (x:(N)word).
    (word_ile:(N)word->(N)word->bool) (a:(N)word) (b:(N)word)
    ==> ((word_ile:(N)word->(N)word->bool) (a:(N)word) (x:(N)word) /\
         (word_ilt:(N)word->(N)word->bool) (x:(N)word) (b:(N)word)) =
        (word_ult:(N)word->(N)word->bool)
        ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (a:(N)word))
        ((word_sub:(N)word->(N)word->(N)word) (b:(N)word) (a:(N)word)) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "!a b x:N word.\n        word_ile a b\n        ==> (word_ile a x /\\ word_ilt x b <=>\n             word_ult (word_sub x a) (word_sub b a))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Using xor as alternative to subtraction.                                  *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast_generic.ml:244:0:__miz3_expression_244_0:0" {miz|parameter x be (N)word;
(val:(N)word->num) (x:(N)word) <
(val:(N)word->num) ((word:num->(N)word) 64)
==> (word_sub:(N)word->(N)word->(N)word) ((word:num->(N)word) 63)
    (x:(N)word) =
    (word_xor:(N)word->(N)word->(N)word) (x:(N)word)
    ((word:num->(N)word) 63) [1] by ACCEPT_TAC (time WORD_AUTO_RULE
  (parse_term
     "val(x:N word) < val(word 64:N word)\n   ==> word_sub (word 63) x = word_xor x (word 63)"));
|miz});;
