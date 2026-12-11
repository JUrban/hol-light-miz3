(* ========================================================================= *)
(* Examples of proving properties of machine words via bit-blasting.         *)
(* ========================================================================= *)

needs "Library/words.ml";;

(* ------------------------------------------------------------------------- *)
(* Wrapper that also expands bounded quantifiers first.                      *)
(* ------------------------------------------------------------------------- *)

let BITBLAST tm =
  let th = (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) tm in
  EQ_MP (SYM th) (BITBLAST_RULE (rand(concl th)));;

(* ------------------------------------------------------------------------- *)
(* For more data, also use the SAT interface and compare with BDD default.   *)
(* ------------------------------------------------------------------------- *)

(****

needs "Cadical/make.ml";;
needs "Minisat/make.ml";;

let BITBLAST_BDD tm =
  let th = (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) tm in
  EQ_MP (SYM th) (BITBLAST_RULE (rand(concl th)))
and BITBLAST_CADICAL tm =
  let th = (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) tm in
  let th' = prove(rand(concl th),BITBLAST_THEN (CONV_TAC o K CADICAL_PROVE)) in
  EQ_MP (SYM th) th'
and BITBLAST_MINISAT tm =
  let th = (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) tm in
  let th' = prove(rand(concl th),BITBLAST_THEN (CONV_TAC o K SAT_PROVE)) in
  EQ_MP (SYM th) th'
and BITBLAST_ZCHAFF tm =
  let th = (ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) tm in
  let th' = prove(rand(concl th),BITBLAST_THEN (CONV_TAC o K ZSAT_PROVE)) in
  EQ_MP (SYM th) th';;

let BITBLAST tm =
  let th1 = (*** Already reports time ***) BITBLAST_BDD tm in
  let th2 = time BITBLAST_CADICAL tm in
  let th3 = time BITBLAST_MINISAT tm in
  let th4 = time BITBLAST_ZCHAFF tm in
  if concl th1 = tm && concl th2 = tm && concl th3 = tm && concl th4 = tm
  then th1 else failwith "BITBLAST: Sanity check failure";;

*****)

(* ------------------------------------------------------------------------- *)
(* Some easy examples.                                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:54:0:__miz3_expression_54_0:0" {miz|parameter x y be (64)word;
(word_xor:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word) =
(word_sub:(64)word->(64)word->(64)word)
((word_or:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word))
((word_and:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term "word_xor x y:int64  = word_sub (word_or x y) (word_and x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:56:0:__miz3_expression_56_0:0" {miz|parameter x y be (64)word;
(word_add:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word) =
(word_sub:(64)word->(64)word->(64)word)
((word_shl:(64)word->num->(64)word)
 ((word_or:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word))
1)
((word_xor:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_add x y:int64 = word_sub (word_shl (word_or x y) 1) (word_xor x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:59:0:__miz3_expression_59_0:0" {miz|parameter x be (64)word;
(word_and:(64)word->(64)word->(64)word)
((word_not:(64)word->(64)word) (x:(64)word))
((word_sub:(64)word->(64)word->(64)word) (x:(64)word)
((word:num->(64)word) 1)) =
(word_not:(64)word->(64)word)
((word_or:(64)word->(64)word->(64)word) (x:(64)word)
((word_neg:(64)word->(64)word) (x:(64)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_and (word_not x) (word_sub x (word 1)):int64 =\n   word_not (word_or x (word_neg x))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:63:0:__miz3_expression_63_0:0" {miz|parameter x be (64)word;
(word_not:(64)word->(64)word)
((word_or:(64)word->(64)word->(64)word) (x:(64)word)
((word_neg:(64)word->(64)word) (x:(64)word))) =
(word_sub:(64)word->(64)word->(64)word)
((word_and:(64)word->(64)word->(64)word) (x:(64)word)
((word_neg:(64)word->(64)word) (x:(64)word)))
((word:num->(64)word) 1) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_not (word_or x (word_neg x)):int64 =\n  word_sub (word_and x (word_neg x)) (word 1)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Ways of getting a carry flag post-hoc.                                    *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:71:0:__miz3_expression_71_0:0" {miz|!(x:(64)word) (y:(64)word).
    ((val:(64)word->num)
     ((word_add:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word)) <
     (val:(64)word->num) (x:(64)word)) =
    ~((val:(64)word->num)
      ((word_add:(64)word->(64)word->(64)word) (x:(64)word)
      (y:(64)word)) =
      (val:(64)word->num) (x:(64)word) +
      (val:(64)word->num) (y:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    val(word_add x y) < val x <=> ~(val(word_add x y) = val(x) + val(y))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:75:0:__miz3_expression_75_0:0" {miz|!(x:(64)word) (y:(64)word).
    ((val:(64)word->num)
     ((word_add:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word)) >=
     (val:(64)word->num) (y:(64)word)) =
    (val:(64)word->num)
    ((word_add:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word)) =
    (val:(64)word->num) (x:(64)word) + (val:(64)word->num) (y:(64)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    val(word_add x y) >= val y <=> val(word_add x y) = val(x) + val(y)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Sign extension from Hacker's Delight 2.5                                  *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:83:0:__miz3_expression_83_0:0" {miz|parameter x be (32)word;
(word_sub:(64)word->(64)word->(64)word)
((word_xor:(64)word->(64)word->(64)word)
 ((word_zx:(32)word->(64)word) (x:(32)word))
((word:num->(64)word) 2147483648))
((word:num->(64)word) 2147483648) =
(word_sx:(32)word->(64)word) (x:(32)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_sub (word_xor ((word_zx:int32->int64) x) (word 0x80000000))\n           (word 0x80000000) =\n  word_sx x"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Sign swaps, from http://graphics.stanford.edu/~seander/bithacks.html      *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:92:0:__miz3_expression_92_0:0" {miz|parameter x be (64)word;
parameter b be bool;
let (m:(64)word) =
    (word_neg:(64)word->(64)word)
    ((word:num->(64)word) ((bitval:bool->num) (b:bool))) in
(word_sub:(64)word->(64)word->(64)word)
((word_xor:(64)word->(64)word->(64)word) (x:(64)word) (m:(64)word))
(m:(64)word) =
(word_xor:(64)word->(64)word->(64)word)
((word_add:(64)word->(64)word->(64)word) (x:(64)word) (m:(64)word))
(m:(64)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let m:int64 = word_neg(word(bitval b)) in\n  word_sub (word_xor x m) m = word_xor (word_add x m) m"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Getting a mask or C condition for a zero test.                            *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:100:0:__miz3_expression_100_0:0" {miz|!(x:(64)word).
    ((word_ushr:(64)word->num->(64)word)
     ((word_or:(64)word->(64)word->(64)word)
      ((word_neg:(64)word->(64)word) (x:(64)word))
     (x:(64)word))
     63 =
     (word:num->(64)word) 1) =
    ~((x:(64)word) = (word:num->(64)word) 0) /\
    ((word_ushr:(64)word->num->(64)word)
     ((word_or:(64)word->(64)word->(64)word)
      ((word_neg:(64)word->(64)word) (x:(64)word))
     (x:(64)word))
     63 =
     (word:num->(64)word) 0) =
    (x:(64)word) =
    (word:num->(64)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n     (word_ushr (word_or (word_neg x) x) 63 = word 1 <=> ~(x = word 0)) /\\\n     (word_ushr (word_or (word_neg x) x) 63 = word 0 <=> x = word 0)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:105:0:__miz3_expression_105_0:0" {miz|!(x:(64)word).
    ((word_ishr:(64)word->num->(64)word)
     ((word_or:(64)word->(64)word->(64)word)
      ((word_neg:(64)word->(64)word) (x:(64)word))
     (x:(64)word))
     63 =
     (word:num->(64)word) 18446744073709551615) =
    ~((x:(64)word) = (word:num->(64)word) 0) /\
    ((word_ishr:(64)word->num->(64)word)
     ((word_or:(64)word->(64)word->(64)word)
      ((word_neg:(64)word->(64)word) (x:(64)word))
     (x:(64)word))
     63 =
     (word:num->(64)word) 0) =
    (x:(64)word) =
    (word:num->(64)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n     (word_ishr (word_or (word_neg x) x) 63 = word 0xFFFFFFFFFFFFFFFF <=>\n      ~(x = word 0)) /\\\n     (word_ishr (word_or (word_neg x) x) 63 = word 0 <=> x = word 0)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Computing popcount.                                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:115:0:__miz3_expression_115_0:0" {miz|!(x:(64)word).
    let (x2:(64)word) =
        (word_sub:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_ushr:(64)word->num->(64)word)
         ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
         ((word:num->(64)word) 12297829382473034410))
        1) in
    let (x4:(64)word) =
        (word_add:(64)word->(64)word->(64)word)
        ((word_and:(64)word->(64)word->(64)word) (x2:(64)word)
        ((word:num->(64)word) 3689348814741910323))
        ((word_ushr:(64)word->num->(64)word)
         ((word_and:(64)word->(64)word->(64)word) (x2:(64)word)
         ((word:num->(64)word) 14757395258967641292))
        2) in
    let (x8:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_add:(64)word->(64)word->(64)word) (x4:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x4:(64)word) 4))
        ((word:num->(64)word) 1085102592571150095) in
    let (x64:(64)word) =
        (word_mul:(64)word->(64)word->(64)word) (x8:(64)word)
        ((word:num->(64)word) 72340172838076673) in
    let (y:(64)word) =
        (word_ushr:(64)word->num->(64)word) (x64:(64)word) 56 in
    (y:(64)word) =
    (word:num->(64)word) ((word_popcount:(64)word->num) (x:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n   let x2  = word_sub x (word_ushr (word_and x (word 0xAAAAAAAAAAAAAAAA)) 1) in\n   let x4  = word_add (word_and x2 (word 0x3333333333333333))\n                      (word_ushr (word_and x2 (word 0xCCCCCCCCCCCCCCCC)) 2) in\n   let x8  = word_and (word_add x4 (word_ushr x4 4))\n                      (word 0x0F0F0F0F0F0F0F0F) in\n   let x64 = word_mul x8 (word 0x101010101010101) in\n   let y = word_ushr x64 56 in\n   y = word(word_popcount x)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:126:0:__miz3_expression_126_0:0" {miz|!(x:(15)word).
    let (u:(64)word) =
        (word_mul:(64)word->(64)word->(64)word)
        ((word_zx:(15)word->(64)word) (x:(15)word))
        ((word:num->(64)word) 562967133814800) in
    let (v:(64)word) =
        (word_and:(64)word->(64)word->(64)word) (u:(64)word)
        ((word:num->(64)word) 1229782938247303441) in
    let (w:(64)word) =
        (word_mul:(64)word->(64)word->(64)word) (v:(64)word)
        ((word:num->(64)word) 1229782938247303441) in
    let (y:(64)word) =
        (word_ushr:(64)word->num->(64)word) (w:(64)word) 60 in
    (y:(64)word) =
    (word:num->(64)word) ((word_popcount:(15)word->num) (x:(15)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:15 word.\n        let u:int64 = word_mul (word_zx x) (word 0x0002000400080010) in\n        let v = word_and u (word 0x1111111111111111) in\n        let w = word_mul v (word 0x1111111111111111) in\n        let y = word_ushr w 60 in\n        y = word(word_popcount x)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Primality checking.                                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:138:0:__miz3_expression_138_0:0" {miz|!(x:(4)word) (y:(4)word).
    (val:(4)word->num) (x:(4)word) * (val:(4)word->num) (y:(4)word) =
    13
    ==> (val:(4)word->num) (x:(4)word) = 1 \/
        (val:(4)word->num) (y:(4)word) = 1 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:nybble y:nybble. val x * val y = 13 ==> val x = 1 \\/ val y = 1"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:141:0:__miz3_expression_141_0:0" {miz|!(x:(8)word) (y:(8)word).
    (val:(8)word->num) (x:(8)word) * (val:(8)word->num) (y:(8)word) =
    241
    ==> (val:(8)word->num) (x:(8)word) = 1 \/
        (val:(8)word->num) (y:(8)word) = 1 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:byte y:byte. val x * val y = 241 ==> val x = 1 \\/ val y = 1"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Parity. See Hacker's Delight 5-2.                                         *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:148:0:__miz3_expression_148_0:0" {miz|!(x:(64)word).
    let (x1:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1) in
    let (x2:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x1:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x1:(64)word) 2) in
    let (x4:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x2:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x2:(64)word) 4) in
    let (x8:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x4:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x4:(64)word) 8) in
    let (x16:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x8:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x8:(64)word) 16) in
    let (x32:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x16:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x16:(64)word) 32) in
    let (y:(64)word) =
        (word_and:(64)word->(64)word->(64)word) (x32:(64)word)
        ((word:num->(64)word) 1) in
    (y:(64)word) =
    (word:num->(64)word)
    ((bitval:bool->num) ((word_oddparity:(64)word->bool) (x:(64)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n        let x1 = word_xor x (word_ushr x 1) in\n        let x2 = word_xor x1 (word_ushr x1 2) in\n        let x4 = word_xor x2 (word_ushr x2 4) in\n        let x8 = word_xor x4 (word_ushr x4 8) in\n        let x16 = word_xor x8 (word_ushr x8 16) in\n        let x32 = word_xor x16 (word_ushr x16 32) in\n        let y = word_and x32 (word 1) in\n        y = word(bitval(word_oddparity x))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:159:0:__miz3_expression_159_0:0" {miz|!(x:(32)word).
    let (x1:(32)word) =
        (word_xor:(32)word->(32)word->(32)word) (x:(32)word)
        ((word_ushr:(32)word->num->(32)word) (x:(32)word) 1) in
    let (x2:(32)word) =
        (word_and:(32)word->(32)word->(32)word)
        ((word_xor:(32)word->(32)word->(32)word) (x1:(32)word)
        ((word_ushr:(32)word->num->(32)word) (x1:(32)word) 2))
        ((word:num->(32)word) 286331153) in
    let (x4:(32)word) =
        (word_mul:(32)word->(32)word->(32)word) (x2:(32)word)
        ((word:num->(32)word) 286331153) in
    let (y:(32)word) =
        (word_and:(32)word->(32)word->(32)word)
        ((word_ushr:(32)word->num->(32)word) (x4:(32)word) 28)
        ((word:num->(32)word) 1) in
    (y:(32)word) =
    (word:num->(32)word)
    ((bitval:bool->num) ((word_oddparity:(32)word->bool) (x:(32)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32.\n        let x1 = word_xor x (word_ushr x 1) in\n        let x2 = word_and (word_xor x1 (word_ushr x1 2)) (word 0x11111111) in\n        let x4 = word_mul x2 (word 0x11111111) in\n        let y = word_and (word_ushr x4 28) (word 1) in\n        y = word(bitval(word_oddparity x))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:167:0:__miz3_expression_167_0:0" {miz|!(x:(32)word).
    let (x1:(32)word) =
        (word_xor:(32)word->(32)word->(32)word) (x:(32)word)
        ((word_ushr:(32)word->num->(32)word) (x:(32)word) 1) in
    let (x2:(32)word) =
        (word_and:(32)word->(32)word->(32)word)
        ((word_xor:(32)word->(32)word->(32)word) (x1:(32)word)
        ((word_ushr:(32)word->num->(32)word) (x1:(32)word) 2))
        ((word:num->(32)word) 286331153) in
    let (x4:(32)word) =
        (word_mul:(32)word->(32)word->(32)word) (x2:(32)word)
        ((word:num->(32)word) 2290649224) in
    let (y:(32)word) =
        (word_ushr:(32)word->num->(32)word) (x4:(32)word) 31 in
    (y:(32)word) =
    (word:num->(32)word)
    ((bitval:bool->num) ((word_oddparity:(32)word->bool) (x:(32)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32.\n        let x1 = word_xor x (word_ushr x 1) in\n        let x2 = word_and (word_xor x1 (word_ushr x1 2)) (word 0x11111111) in\n        let x4 = word_mul x2 (word 0x88888888) in\n        let y = word_ushr x4 31 in\n        y = word(bitval(word_oddparity x))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Non-overflowing average                                                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:179:0:__miz3_expression_179_0:0" {miz|!(x:(64)word) (y:(64)word).
    (word_ushr:(65)word->num->(65)word)
    ((word_add:(65)word->(65)word->(65)word)
     ((word_zx:(64)word->(65)word) (x:(64)word))
    ((word_zx:(64)word->(65)word) (y:(64)word)))
    1 =
    (word_zx:(64)word->(65)word)
    ((word_add:(64)word->(64)word->(64)word)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))
    ((word_ushr:(64)word->num->(64)word)
     ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))
    1)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_ushr (word_add (word_zx x) (word_zx y)) 1 :65 word =\n        word_zx (word_add (word_and x y) (word_ushr (word_xor x y) 1))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:184:0:__miz3_expression_184_0:0" {miz|!(x:(64)word) (y:(64)word).
    (word_ushr:(128)word->num->(128)word)
    ((word_add:(128)word->(128)word->(128)word)
     ((word_zx:(64)word->(128)word) (x:(64)word))
    ((word_zx:(64)word->(128)word) (y:(64)word)))
    1 =
    (word_zx:(64)word->(128)word)
    ((word_add:(64)word->(64)word->(64)word)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))
    ((word_ushr:(64)word->num->(64)word)
     ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))
    1)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_ushr (word_add (word_zx x) (word_zx y)) 1 :int128 =\n        word_zx (word_add (word_and x y) (word_ushr (word_xor x y) 1))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:189:0:__miz3_expression_189_0:0" {miz|!(x:(64)word) (y:(64)word).
    (word_ushr:(65)word->num->(65)word)
    ((word_add:(65)word->(65)word->(65)word)
     ((word_zx:(64)word->(65)word) (x:(64)word))
    ((word_zx:(64)word->(65)word) (y:(64)word)))
    1 =
    (word_zx:(64)word->(65)word)
    ((word_add:(64)word->(64)word->(64)word)
     ((word_add:(64)word->(64)word->(64)word)
      ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1)
     ((word_ushr:(64)word->num->(64)word) (y:(64)word) 1))
    ((word_and:(64)word->(64)word->(64)word)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))
    ((word:num->(64)word) 1))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_ushr (word_add (word_zx x) (word_zx y)) 1 :65 word =\n        word_zx (word_add (word_add (word_ushr x 1) (word_ushr y 1))\n                          (word_and (word_and x y) (word 1)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Isolating lowest 0 bit ("Matters Computational", 1.3.1).                  *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:199:0:__miz3_expression_199_0:0" {miz|!(x:(64)word).
    let (x':(64)word) = (word_not:(64)word->(64)word) (x:(64)word) in
    (word_and:(64)word->(64)word->(64)word) (x':(64)word)
    ((word_neg:(64)word->(64)word) (x':(64)word)) =
    (word_and:(64)word->(64)word->(64)word)
    ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
    ((word_add:(64)word->(64)word->(64)word) (x:(64)word)
    ((word:num->(64)word) 1)))
    ((word_not:(64)word->(64)word) (x:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64. let x' = word_not x in\n            word_and x' (word_neg x') =\n            word_and (word_xor x (word_add x (word 1))) (word_not x)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Gray codes are injective.                                                 *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:208:0:__miz3_expression_208_0:0" {miz|parameter x y be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1)) in
(gray:(64)word->(64)word) (x:(64)word) =
(gray:(64)word->(64)word) (y:(64)word)
==> (x:(64)word) = (y:(64)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1) in\n        gray x = gray y ==> x = y"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Gray code parity is the same as the LSB of the input.                     *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:216:0:__miz3_expression_216_0:0" {miz|parameter x be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1)) in
(word:num->(8)word)
((bitval:bool->num)
((word_oddparity:(64)word->bool)
((gray:(64)word->(64)word) (x:(64)word)))) =
(word:num->(8)word)
((bitval:bool->num) ((bit:num->(64)word->bool) 0 (x:(64)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1) in\n        word(bitval(word_oddparity(gray x))):byte =\n        word(bitval(bit 0 x))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Recognizing powers of 2 (or zero).                                        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:225:0:__miz3_expression_225_0:0" {miz|parameter x be (64)word;
((word_and:(64)word->(64)word->(64)word) (x:(64)word)
 ((word_sub:(64)word->(64)word->(64)word) (x:(64)word)
 ((word:num->(64)word) 1)) =
 (word:num->(64)word) 0) =
(word_and:(8)word->(8)word->(8)word)
((word:num->(8)word) ((word_popcount:(64)word->num) (x:(64)word)))
((word_not:(8)word->(8)word) ((word:num->(8)word) 1)) =
(word:num->(8)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_and x (word_sub x (word 1)):int64 = word 0 <=>\n  word_and (word(word_popcount x):byte) (word_not(word 1)) = word 0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:229:0:__miz3_expression_229_0:0" {miz|parameter x be (64)word;
((word_and:(64)word->(64)word->(64)word) (x:(64)word)
 ((word_sub:(64)word->(64)word->(64)word) (x:(64)word)
 ((word:num->(64)word) 1)) =
 (word:num->(64)word) 0) =
((word_popcount:(64)word->num) (x:(64)word) = 0 \/
 (word_popcount:(64)word->num) (x:(64)word) = 1) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "word_and x (word_sub x (word 1)):int64 = word 0 <=>\n  word_popcount x = 0 \\/ word_popcount x = 1"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Adjacent Gray codes differ in one bit (several formulations).             *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:237:0:__miz3_expression_237_0:0" {miz|parameter x be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1))
and (pow2orzero:(64)word->bool) =
    (\(x:(64)word).
         (word_and:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_sub:(64)word->(64)word->(64)word) (x:(64)word)
         ((word:num->(64)word) 1)) =
         (word:num->(64)word) 0) in
(pow2orzero:(64)word->bool)
((word_xor:(64)word->(64)word->(64)word)
 ((gray:(64)word->(64)word) (x:(64)word))
((gray:(64)word->(64)word)
((word_add:(64)word->(64)word->(64)word) (x:(64)word)
((word:num->(64)word) 1)))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1)\n  and pow2orzero = \\x:int64. word_and x (word_sub x (word 1)) = word 0 in\n  pow2orzero(word_xor (gray x) (gray (word_add x (word 1))))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:242:0:__miz3_expression_242_0:0" {miz|parameter x be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1))
and (pow2:(64)word->bool) =
    (\(x:(64)word).
         (word_and:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_sub:(64)word->(64)word->(64)word) (x:(64)word)
         ((word:num->(64)word) 1)) =
         (word:num->(64)word) 0 /\
         ~((x:(64)word) = (word:num->(64)word) 0)) in
(pow2:(64)word->bool)
((word_xor:(64)word->(64)word->(64)word)
 ((gray:(64)word->(64)word) (x:(64)word))
((gray:(64)word->(64)word)
((word_add:(64)word->(64)word->(64)word) (x:(64)word)
((word:num->(64)word) 1)))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1)\n  and pow2 = \\x:int64. word_and x (word_sub x (word 1)) = word 0 /\\\n                       ~(x = word 0) in\n  pow2(word_xor (gray x) (gray (word_add x (word 1))))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:248:0:__miz3_expression_248_0:0" {miz|parameter x be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1)) in
(word:num->(8)word)
((word_popcount:(64)word->num)
((word_xor:(64)word->(64)word->(64)word)
 ((gray:(64)word->(64)word) (x:(64)word))
((gray:(64)word->(64)word)
((word_add:(64)word->(64)word->(64)word) (x:(64)word)
((word:num->(64)word) 1))))) =
(word:num->(8)word) 1 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1) in\n  word(word_popcount(word_xor (gray x) (gray (word_add x (word 1))))):byte =\n  word 1"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Iterated application of Gray code.                                        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:257:0:__miz3_expression_257_0:0" {miz|parameter x be (64)word;
let (gray:(64)word->(64)word) =
    (\(x:(64)word).
         (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
         ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1)) in
(gray:(64)word->(64)word) ((gray:(64)word->(64)word) (x:(64)word)) =
(word_xor:(64)word->(64)word->(64)word) (x:(64)word)
((word_ushr:(64)word->num->(64)word) (x:(64)word) 2) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:int64. word_xor x (word_ushr x 1) in\n  gray(gray x) = word_xor x (word_ushr x 2)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:261:0:__miz3_expression_261_0:0" {miz|parameter x be (8)word;
let (gray:(8)word->(8)word) =
    (\(x:(8)word).
         (word_xor:(8)word->(8)word->(8)word) (x:(8)word)
         ((word_ushr:(8)word->num->(8)word) (x:(8)word) 1)) in
(gray:(8)word->(8)word)
((gray:(8)word->(8)word)
((gray:(8)word->(8)word)
((gray:(8)word->(8)word)
((gray:(8)word->(8)word)
((gray:(8)word->(8)word)
((gray:(8)word->(8)word) ((gray:(8)word->(8)word) (x:(8)word)))))))) =
(x:(8)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let gray = \\x:byte. word_xor x (word_ushr x 1) in\n  gray(gray(gray(gray(gray(gray(gray(gray x))))))) = x"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Something involving the more complicated constructs.                      *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:269:0:__miz3_expression_269_0:0" {miz|!(x:(64)word) (y:(64)word).
    (word_clz:(64)word->num)
    ((word_or:(64)word->(64)word->(64)word) (x:(64)word) (y:(64)word)) <=
    (word_clz:(64)word->num) (x:(64)word) [1] by ACCEPT_TAC (BITBLAST (parse_term "!x y:int64. word_clz(word_or x y) <= word_clz x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:272:0:__miz3_expression_272_0:0" {miz|!(x:(32)word).
    (word_popcount:(32)word->num)
    ((word_add:(32)word->(32)word->(32)word) (x:(32)word)
    ((word:num->(32)word) 1)) =
    1
    ==> (word_ctz:(32)word->num) (x:(32)word) = 0 \/
        (word_ctz:(32)word->num) (x:(32)word) = 32 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. word_popcount(word_add x (word 1)) = 1\n            ==> word_ctz x = 0 \\/ word_ctz x = 32"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:276:0:__miz3_expression_276_0:0" {miz|!(x:(32)word).
    ~((x:(32)word) = (word:num->(32)word) 0)
    ==> (word_popcount:(32)word->num)
        ((word_sub:(32)word->(32)word->(32)word) (x:(32)word)
        ((word:num->(32)word) 1)) +
        1 =
        (word_popcount:(32)word->num) (x:(32)word) +
        (word_ctz:(32)word->num) (x:(32)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. ~(x = word 0)\n            ==> word_popcount(word_sub x (word 1)) + 1 =\n                word_popcount x + word_ctz x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:281:0:__miz3_expression_281_0:0" {miz|!(x:(32)word).
    ((word_clz:(32)word->num) (x:(32)word) +
     (word_popcount:(32)word->num) (x:(32)word) +
     (word_ctz:(32)word->num) (x:(32)word) =
     32) =
    (~((x:(32)word) = (word:num->(32)word) 0) /\
     (word_and:(32)word->(32)word->(32)word)
     ((word_add:(32)word->(32)word->(32)word)
      ((word_or:(32)word->(32)word->(32)word) (x:(32)word)
      ((word_sub:(32)word->(32)word->(32)word) (x:(32)word)
      ((word:num->(32)word) 1)))
     ((word:num->(32)word) 1))
     (x:(32)word) =
     (word:num->(32)word) 0) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. word_clz x + word_popcount x + word_ctz x = 32 <=>\n           ~(x = word 0) /\\\n           word_and (word_add (word_or x (word_sub x (word 1))) (word 1)) x =\n           word 0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:287:0:__miz3_expression_287_0:0" {miz|!(x:(32)word).
    ((word_popcount:(32)word->num) (x:(32)word) = 0 \/
     (word_popcount:(32)word->num) (x:(32)word) = 1) =
    (word_and:(32)word->(32)word->(32)word) (x:(32)word)
    ((word_sub:(32)word->(32)word->(32)word) (x:(32)word)
    ((word:num->(32)word) 1)) =
    (word:num->(32)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. word_popcount x = 0 \\/ word_popcount x = 1 <=>\n            word_and x (word_sub x (word 1)) = word 0"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:291:0:__miz3_expression_291_0:0" {miz|!(x:(32)word).
    ((word_popcount:(32)word->num) (x:(32)word) = 1) =
    (word_or:(32)word->(32)word->(32)word)
    ((word_not:(32)word->(32)word)
    ((word_ishr:(32)word->num->(32)word)
     ((word_or:(32)word->(32)word->(32)word) (x:(32)word)
     ((word_neg:(32)word->(32)word) (x:(32)word)))
    31))
    ((word_and:(32)word->(32)word->(32)word) (x:(32)word)
    ((word_sub:(32)word->(32)word->(32)word) (x:(32)word)
    ((word:num->(32)word) 1))) =
    (word:num->(32)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. word_popcount x = 1 <=>\n            word_or (word_not(word_ishr (word_or x (word_neg x)) 31))\n                    (word_and x (word_sub x (word 1))) =\n            word 0"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Alternative emulation for ctz in terms of popcount.                       *)
(* ------------------------------------------------------------------------- *)

(***
 http://aggregate.org/MAGIC/#SIMD%20Within%20A%20Register%20(SWAR)%20Operations
 ***)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:305:0:__miz3_expression_305_0:0" {miz|!(x:(32)word).
    (word:num->(8)word) ((word_ctz:(32)word->num) (x:(32)word)) =
    (word:num->(8)word)
    ((word_popcount:(32)word->num)
    ((word_sub:(32)word->(32)word->(32)word)
     ((word_and:(32)word->(32)word->(32)word) (x:(32)word)
     ((word_neg:(32)word->(32)word) (x:(32)word)))
    ((word:num->(32)word) 1))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int32. word(word_ctz x):byte =\n            word(word_popcount(word_sub (word_and x (word_neg x)) (word 1)))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:309:0:__miz3_expression_309_0:0" {miz|!(x:(64)word).
    (word:num->(8)word) ((word_ctz:(64)word->num) (x:(64)word)) =
    (word:num->(8)word)
    ((word_popcount:(64)word->num)
    ((word_sub:(64)word->(64)word->(64)word)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     ((word_neg:(64)word->(64)word) (x:(64)word)))
    ((word:num->(64)word) 1))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64. word(word_ctz x):byte =\n            word(word_popcount(word_sub (word_and x (word_neg x)) (word 1)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Comparing leading zero counts (Hacker's Delight again).                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:317:0:__miz3_expression_317_0:0" {miz|!(x:(64)word) (y:(64)word).
    ((word_clz:(64)word->num) (x:(64)word) =
     (word_clz:(64)word->num) (y:(64)word)) =
    ((val:(64)word->num)
     ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word)) <=
     (val:(64)word->num)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     (y:(64)word))) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_clz x = word_clz y <=> val(word_xor x y) <= val(word_and x y)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:321:0:__miz3_expression_321_0:0" {miz|!(x:(64)word) (y:(64)word).
    ((word_clz:(64)word->num) (x:(64)word) <
     (word_clz:(64)word->num) (y:(64)word)) =
    ((val:(64)word->num)
     ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
     ((word_not:(64)word->(64)word) (y:(64)word))) >
     (val:(64)word->num) (y:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_clz x < word_clz y <=> val(word_and x (word_not y)) > val y"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:325:0:__miz3_expression_325_0:0" {miz|!(x:(64)word) (y:(64)word).
    ((word_clz:(64)word->num) (x:(64)word) <=
     (word_clz:(64)word->num) (y:(64)word)) =
    ((val:(64)word->num)
     ((word_and:(64)word->(64)word->(64)word)
      ((word_not:(64)word->(64)word) (x:(64)word))
     (y:(64)word)) <=
     (val:(64)word->num) (x:(64)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n        word_clz x <= word_clz y <=> val(word_and (word_not x) y) <= val x"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Basic SWAR byte operations. Somewhat well-known methods, e.g.             *)
(* https://www.chessprogramming.org/SIMD_and_SWAR_Techniques                 *)
(* ------------------------------------------------------------------------- *)

(*** Addition ***)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:336:0:__miz3_expression_336_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (h:(64)word) = (word:num->(64)word) 9259542123273814144
    and (l:(?187399)word) = (word:num->(?187399)word) 72340172838076673 in
    let (s:(64)word) =
        (word_add:(64)word->(64)word->(64)word)
        ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_not:(64)word->(64)word) (h:(64)word)))
        ((word_and:(64)word->(64)word->(64)word) (y:(64)word)
        ((word_not:(64)word->(64)word) (h:(64)word)))
    and (t:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        (y:(64)word))
        (h:(64)word) in
    let (z:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (s:(64)word)
        (t:(64)word) in
    !(i:num).
        (i:num) < 8
        ==> (word_subword:(64)word->num#num->(8)word) (z:(64)word)
            (8 * (i:num),8) =
            (word_add:(8)word->(8)word->(8)word)
            ((word_subword:(64)word->num#num->(8)word) (x:(64)word)
            (8 * (i:num),8))
            ((word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8)) [1] by MIZ3_HOL_RULE (BITBLAST
  (parse_term
     "!x y:int64.\n    let h = word 0x8080808080808080\n    and l = word 0x0101010101010101 in\n    let s = word_add (word_and x (word_not h)) (word_and y (word_not h))\n    and t = word_and (word_xor x y) h in\n    let z = word_xor s t in\n    !i. i < 8 ==> word_subword z (8*i,8) :byte =\n                  word_add (word_subword x (8*i,8)) (word_subword y (8*i,8))"));
|miz});;

(*** Subtraction ***)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:348:0:__miz3_expression_348_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (h:(64)word) = (word:num->(64)word) 9259542123273814144
    and (l:(?187513)word) = (word:num->(?187513)word) 72340172838076673 in
    let (s:(64)word) =
        (word_sub:(64)word->(64)word->(64)word)
        ((word_or:(64)word->(64)word->(64)word) (x:(64)word)
        (h:(64)word))
        ((word_and:(64)word->(64)word->(64)word) (y:(64)word)
        ((word_not:(64)word->(64)word) (h:(64)word)))
    and (t:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_not:(64)word->(64)word) (y:(64)word)))
        (h:(64)word) in
    let (z:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (s:(64)word)
        (t:(64)word) in
    !(i:num).
        (i:num) < 8
        ==> (word_subword:(64)word->num#num->(8)word) (z:(64)word)
            (8 * (i:num),8) =
            (word_sub:(8)word->(8)word->(8)word)
            ((word_subword:(64)word->num#num->(8)word) (x:(64)word)
            (8 * (i:num),8))
            ((word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8)) [1] by MIZ3_HOL_RULE (BITBLAST
  (parse_term
     "!x y:int64.\n    let h = word 0x8080808080808080\n    and l = word 0x0101010101010101 in\n    let s = word_sub (word_or x h) (word_and y (word_not h))\n    and t = word_and (word_xor x (word_not y)) h in\n    let z = word_xor s t in\n    !i. i < 8 ==> word_subword z (8*i,8) :byte =\n                  word_sub (word_subword x (8*i,8)) (word_subword y (8*i,8))"));
|miz});;

(*** Average ***)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:360:0:__miz3_expression_360_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (l:(64)word) = (word:num->(64)word) 72340172838076673 in
    let (z:(64)word) =
        (word_add:(64)word->(64)word->(64)word)
        ((word_and:(64)word->(64)word->(64)word) (x:(64)word)
        (y:(64)word))
        ((word_ushr:(64)word->num->(64)word)
         ((word_and:(64)word->(64)word->(64)word)
          ((word_xor:(64)word->(64)word->(64)word) (x:(64)word)
          (y:(64)word))
         ((word_not:(64)word->(64)word) (l:(64)word)))
        1) in
    !(i:num).
        (i:num) < 8
        ==> (word_zx:(8)word->(9)word)
            ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
            (8 * (i:num),8)) =
            (word_ushr:(9)word->num->(9)word)
            ((word_add:(9)word->(9)word->(9)word)
             ((word_zx:(8)word->(9)word)
             ((word_subword:(64)word->num#num->(8)word) (x:(64)word)
             (8 * (i:num),8)))
            ((word_zx:(8)word->(9)word)
            ((word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8))))
            1 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    let l = word 0x0101010101010101 in\n    let z = word_add (word_and x y)\n                     (word_ushr (word_and (word_xor x y) (word_not l)) 1) in\n    !i. i < 8\n        ==> word_zx (word_subword z (8*i,8) :byte):9 word =\n            word_ushr (word_add (word_zx (word_subword x (8*i,8) :byte))\n                                (word_zx (word_subword y (8*i,8) :byte))) 1"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* SWAR comparison.                                                          *)
(* https://tldp.org/HOWTO/Parallel-Processing-HOWTO-4.html                   *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:375:0:__miz3_expression_375_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (m:(64)word) = (word:num->(64)word) 9187201950435737471 in
    let (d:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        (y:(64)word) in
    let (w:(64)word) =
        (word_add:(64)word->(64)word->(64)word)
        ((word_and:(64)word->(64)word->(64)word) (d:(64)word)
        (m:(64)word))
        (m:(64)word) in
    let (z:(64)word) =
        (word_not:(64)word->(64)word)
        ((word_or:(64)word->(64)word->(64)word)
         ((word_or:(64)word->(64)word->(64)word) (d:(64)word)
         (m:(64)word))
        (w:(64)word)) in
    !(i:num).
        (i:num) < 8
        ==> ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 0) =
            ~((word_subword:(64)word->num#num->(8)word) (x:(64)word)
              (8 * (i:num),8) =
              (word_subword:(64)word->num#num->(8)word) (y:(64)word)
              (8 * (i:num),8)) /\
            ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 128) =
            (word_subword:(64)word->num#num->(8)word) (x:(64)word)
            (8 * (i:num),8) =
            (word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    let m = word 0x7F7F7F7F7F7F7F7F in\n    let d = word_xor x y in\n    let w = word_add (word_and d m) m in\n    let z = word_not (word_or (word_or d m) w) in\n    !i. i < 8\n        ==> (word_subword z (8*i,8) :byte = word 0 <=>\n             ~(word_subword x (8*i,8):byte = word_subword y (8*i,8))) /\\\n            (word_subword z (8*i,8) :byte = word 0x80 <=>\n             word_subword x (8*i,8):byte = word_subword y (8*i,8))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:387:0:__miz3_expression_387_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (h:(64)word) = (word:num->(64)word) 9259542123273814144 in
    let (d:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        (y:(64)word) in
    let (w:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_sub:(64)word->(64)word->(64)word)
         ((word_or:(64)word->(64)word->(64)word)
          ((word_ushr:(64)word->num->(64)word) (d:(64)word) 1)
         (h:(64)word))
        (d:(64)word))
        (h:(64)word) in
    let (z:(64)word) =
        (word_sub:(64)word->(64)word->(64)word)
        ((word_shl:(64)word->num->(64)word) (w:(64)word) 1)
        ((word_ushr:(64)word->num->(64)word) (w:(64)word) 7) in
    !(i:num).
        (i:num) < 8
        ==> ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 0) =
            ~((word_subword:(64)word->num#num->(8)word) (x:(64)word)
              (8 * (i:num),8) =
              (word_subword:(64)word->num#num->(8)word) (y:(64)word)
              (8 * (i:num),8)) /\
            ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 255) =
            (word_subword:(64)word->num#num->(8)word) (x:(64)word)
            (8 * (i:num),8) =
            (word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    let h = word 0x8080808080808080 in\n    let d = word_xor x y in\n    let w = word_and (word_sub (word_or (word_ushr d 1) h) d) h in\n    let z = word_sub (word_shl w 1) (word_ushr w 7) in\n    !i. i < 8\n        ==> (word_subword z (8*i,8) :byte = word 0 <=>\n             ~(word_subword x (8*i,8):byte = word_subword y (8*i,8))) /\\\n            (word_subword z (8*i,8) :byte = word 0xFF <=>\n             word_subword x (8*i,8):byte = word_subword y (8*i,8))"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:399:0:__miz3_expression_399_0:0" {miz|!(x:(64)word) (y:(64)word).
    let (h:(64)word) = (word:num->(64)word) 9259542123273814144 in
    let (m:(64)word) = (word_not:(64)word->(64)word) (h:(64)word) in
    let (d:(64)word) =
        (word_xor:(64)word->(64)word->(64)word) (x:(64)word)
        (y:(64)word) in
    let (w:(64)word) =
        (word_add:(64)word->(64)word->(64)word)
        ((word_and:(64)word->(64)word->(64)word) (d:(64)word)
        (m:(64)word))
        (m:(64)word) in
    let (z:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_or:(64)word->(64)word->(64)word) (w:(64)word)
        (d:(64)word))
        (h:(64)word) in
    !(i:num).
        (i:num) < 8
        ==> ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 0) =
            (word_subword:(64)word->num#num->(8)word) (x:(64)word)
            (8 * (i:num),8) =
            (word_subword:(64)word->num#num->(8)word) (y:(64)word)
            (8 * (i:num),8) /\
            ((word_subword:(64)word->num#num->(8)word) (z:(64)word)
             (8 * (i:num),8) =
             (word:num->(8)word) 128) =
            ~((word_subword:(64)word->num#num->(8)word) (x:(64)word)
              (8 * (i:num),8) =
              (word_subword:(64)word->num#num->(8)word) (y:(64)word)
              (8 * (i:num),8)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x y:int64.\n    let h = word 0x8080808080808080 in\n    let m = word_not h in\n    let d = word_xor x y in\n    let w = word_add (word_and d m) m in\n    let z = word_and (word_or w d) h in\n   !i. i < 8\n        ==> (word_subword z (8*i,8) :byte = word 0 <=>\n             word_subword x (8*i,8):byte = word_subword y (8*i,8)) /\\\n            (word_subword z (8*i,8) :byte = word 0x80 <=>\n             ~(word_subword x (8*i,8):byte = word_subword y (8*i,8)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Alan Mycroft's test for a zero byte (Knuth 7.1.3, formula 90).            *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:416:0:__miz3_expression_416_0:0" {miz|parameter x be (64)word;
let (h:(64)word) = (word:num->(64)word) 9259542123273814144
and (l:(64)word) = (word:num->(64)word) 72340172838076673 in
((word_and:(64)word->(64)word->(64)word) (h:(64)word)
 ((word_and:(64)word->(64)word->(64)word)
  ((word_sub:(64)word->(64)word->(64)word) (x:(64)word) (l:(64)word))
 ((word_not:(64)word->(64)word) (x:(64)word))) =
 (word:num->(64)word) 0) =
(!(i:num).
     (i:num) < 8
     ==> ~((word_subword:(64)word->num#num->(8)word) (x:(64)word)
           (8 * (i:num),8) =
           (word:num->(8)word) 0)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "let h = word 0x8080808080808080\n  and l = word 0x0101010101010101 in\n  word_and h (word_and (word_sub x l) (word_not x)):int64 = word 0 <=>\n  !i. i < 8\n      ==> ~(word_subword x (8*i,8) :byte = word 0)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Validity checking for packed BCD                                          *)
(* https://homepage.divms.uiowa.edu/~jones/bcd/bcd.html                      *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:428:0:__miz3_expression_428_0:0" {miz|!(a:(32)word).
    let (w:(32)word) =
        (word_xor:(32)word->(32)word->(32)word)
        ((word_add:(32)word->(32)word->(32)word) (a:(32)word)
        ((word:num->(32)word) 107374182))
        (a:(32)word) in
    let (z:(32)word) =
        (word_and:(32)word->(32)word->(32)word) (w:(32)word)
        ((word:num->(32)word) 286331152) in
    (!(i:num).
         (i:num) < 7
         ==> (val:(4)word->num)
             ((word_subword:(32)word->num#num->(4)word) (a:(32)word)
             (4 * (i:num),4)) <
             10) =
    (z:(32)word) =
    (word:num->(32)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!a:int32.\n        let w = word_xor (word_add a (word 0x06666666)) a in\n        let z = word_and w (word 0x11111110) in\n        ((!i. i < 7\n              ==> val(word_subword a (4*i,4):nybble) < 10)\n         <=> z = word 0)"));
|miz});;

(*** A variant including the top digit in the check ***)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:438:0:__miz3_expression_438_0:0" {miz|!(a:(32)word).
    let (a':(32)word) =
        (word_ushr:(32)word->num->(32)word) (a:(32)word) 1 in
    let (w:(32)word) =
        (word_xor:(32)word->(32)word->(32)word)
        ((word_add:(32)word->(32)word->(32)word) (a':(32)word)
        ((word:num->(32)word) 858993459))
        (a':(32)word) in
    let (z:(32)word) =
        (word_and:(32)word->(32)word->(32)word) (w:(32)word)
        ((word:num->(32)word) 2290649224) in
    (!(i:num).
         (i:num) < 8
         ==> (val:(4)word->num)
             ((word_subword:(32)word->num#num->(4)word) (a:(32)word)
             (4 * (i:num),4)) <
             10) =
    (z:(32)word) =
    (word:num->(32)word) 0 [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!a:int32.\n        let a' = word_ushr a 1 in\n        let w = word_xor (word_add a' (word 0x33333333)) a' in\n        let z = word_and w (word 0x88888888) in\n        ((!i. i < 8\n              ==> val(word_subword a (4*i,4):nybble) < 10)\n         <=> z = word 0)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Modular inverse approximation magic                                       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:451:0:__miz3_expression_451_0:0" {miz|!(a:(5)word).
    let (x:(5)word) =
        (word_xor:(5)word->(5)word->(5)word)
        ((word_sub:(5)word->(5)word->(5)word) (a:(5)word)
        ((word_shl:(5)word->num->(5)word) (a:(5)word) 2))
        ((word:num->(5)word) 2) in
    (bit:num->(5)word->bool) 0 (a:(5)word)
    ==> (word_mul:(5)word->(5)word->(5)word) (a:(5)word) (x:(5)word) =
        (word_neg:(5)word->(5)word) ((word:num->(5)word) 1) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!a:5 word.\n        let x = word_xor (word_sub a (word_shl a 2)) (word 2) in\n        bit 0 a ==> word_mul a x = word_neg(word 1)"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:456:0:__miz3_expression_456_0:0" {miz|!(a:(4)word).
    let (x:(4)word) =
        (word_sub:(4)word->(4)word->(4)word)
        ((word_shl:(4)word->num->(4)word)
         ((word_and:(4)word->(4)word->(4)word)
          ((word_sub:(4)word->(4)word->(4)word) ((word:num->(4)word) 1)
          (a:(4)word))
         ((word:num->(4)word) 4))
        1)
        (a:(4)word) in
    (bit:num->(4)word->bool) 0 (a:(4)word)
    ==> (word_mul:(4)word->(4)word->(4)word) (a:(4)word) (x:(4)word) =
        (word_neg:(4)word->(4)word) ((word:num->(4)word) 1) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!a:4 word.\n   let x = word_sub (word_shl (word_and (word_sub (word 1) a) (word 4)) 1) a in\n   bit 0 a ==> word_mul a x = word_neg(word 1)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Various ways of counting leading zeros - Hacker's Delight 5-15 etc.       *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:465:0:__miz3_expression_465_0:0" {miz|!(x:(64)word).
    let (x1:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x:(64)word) 1) in
    let (x2:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x1:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x1:(64)word) 2) in
    let (x4:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x2:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x2:(64)word) 4) in
    let (x8:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x4:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x4:(64)word) 8) in
    let (x16:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x8:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x8:(64)word) 16) in
    let (x32:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x16:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x16:(64)word) 32) in
    (word_popcount:(64)word->num)
    ((word_not:(64)word->(64)word) (x32:(64)word)) =
    (word_clz:(64)word->num) (x:(64)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n        let x1 = word_or x (word_ushr x 1) in\n        let x2 = word_or x1 (word_ushr x1 2) in\n        let x4 = word_or x2 (word_ushr x2 4) in\n        let x8 = word_or x4 (word_ushr x4 8) in\n        let x16 = word_or x8 (word_ushr x8 16) in\n        let x32 = word_or x16 (word_ushr x16 32) in\n        word_popcount(word_not x32) = word_clz x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:475:0:__miz3_expression_475_0:0" {miz|!(x:(64)word).
    let (x1:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x:(64)word) 32) in
    let (x2:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x1:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x1:(64)word) 16) in
    let (x4:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x2:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x2:(64)word) 8) in
    let (x8:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x4:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x4:(64)word) 4) in
    let (x16:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x8:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x8:(64)word) 2) in
    let (x32:(64)word) =
        (word_or:(64)word->(64)word->(64)word) (x16:(64)word)
        ((word_ushr:(64)word->num->(64)word) (x16:(64)word) 1) in
    (word_popcount:(64)word->num)
    ((word_not:(64)word->(64)word) (x32:(64)word)) =
    (word_clz:(64)word->num) (x:(64)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:int64.\n        let x1 = word_or x (word_ushr x 32) in\n        let x2 = word_or x1 (word_ushr x1 16) in\n        let x4 = word_or x2 (word_ushr x2 8) in\n        let x8 = word_or x4 (word_ushr x4 4) in\n        let x16 = word_or x8 (word_ushr x8 2) in\n        let x32 = word_or x16 (word_ushr x16 1) in\n        word_popcount(word_not x32) = word_clz x"));
|miz});;

BITBLAST
  `!x:int64.
   (if x = word 0 then word 64 else
    let n = word 0 in
    let x0,n0 = if val x <= 0x00000000FFFFFFFF
                then word_shl x 32,word_add n (word 32) else x,n in
    let x1,n1 = if val x0 <= 0x0000FFFFFFFFFFFF
                then word_shl x0 16,word_add n0 (word 16) else x0,n0 in
    let x2,n2 = if val x1 <= 0x00FFFFFFFFFFFFFF
                then word_shl x1 8,word_add n1 (word 8) else x1,n1 in
    let x3,n3 = if val x2 <= 0x0FFFFFFFFFFFFFFF
                then word_shl x2 4,word_add n2 (word 4) else x2,n2 in
    let x4,n4 = if val x3 <= 0x3FFFFFFFFFFFFFFF
                then word_shl x3 2,word_add n3 (word 2) else x3,n3 in
    if val x4 <= 0x7FFFFFFFFFFFFFFF then word_add n4 (word 1) else n4):int64 =
   word(word_clz x)`;;

BITBLAST
 `!x:int64.
        let MASK32 = word 0xFFFFFFFF00000000
        and MASK16 = word 0xFFFF0000FFFF0000
        and MASK8 = word 0xFF00FF00FF00FF00
        and MASK4 = word 0xF0F0F0F0F0F0F0F0
        and MASK2 = word 0xCCCCCCCCCCCCCCCC
        and MASK1 = word 0xAAAAAAAAAAAAAAAA in
        (if x = word 0 then 64 else
         (if val(word_and x MASK32) < val(word_and x (word_not MASK32))
          then 32 else 0) +
         (if val(word_and x MASK16) < val(word_and x (word_not MASK16))
          then 16 else 0) +
         (if val(word_and x MASK8) < val(word_and x (word_not MASK8))
          then 8 else 0) +
         (if val(word_and x MASK4) < val(word_and x (word_not MASK4))
          then 4 else 0) +
         (if val(word_and x MASK2) < val(word_and x (word_not MASK2))
          then 2 else 0) +
         (if val(word_and x MASK1) < val(word_and x (word_not MASK1))
          then 1 else 0)) =
    word_clz x`;;

(* ------------------------------------------------------------------------- *)
(* Reversing bits in a byte; Sean Anderson's refinment of Schroeppel's idea. *)
(* https://graphics.stanford.edu/~seander/bithacks.html#ReverseByteWith64Bits*)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:530:0:__miz3_expression_530_0:0" {miz|!(x:(8)word).
    let (f:(64)word) =
        (word_mul:(64)word->(64)word->(64)word)
        ((word_zx:(8)word->(64)word) (x:(8)word))
        ((word:num->(64)word) 2149582850) in
    let (s:(64)word) =
        (word_and:(64)word->(64)word->(64)word) (f:(64)word)
        ((word:num->(64)word) 36578664720) in
    let (m:(64)word) =
        (word_mul:(64)word->(64)word->(64)word) (s:(64)word)
        ((word:num->(64)word) 4311810305) in
    let (l:(64)word) =
        (word_ushr:(64)word->num->(64)word) (m:(64)word) 32 in
    (word_zx:(64)word->(8)word) (l:(64)word) =
    (word_reversefields:num->(8)word->(8)word) 1 (x:(8)word) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:byte.\n     let f = word_mul (word_zx x) (word 0x80200802:int64) in\n     let s = word_and f (word 0x0884422110) in\n     let m = word_mul s (word 0x0101010101) in\n     let l = word_ushr m 32 in\n     word_zx l = word_reversefields 1 x"));
|miz});;

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:538:0:__miz3_expression_538_0:0" {miz|!(x:(8)word).
    let (f:(64)word) =
        (word_mul:(64)word->(64)word->(64)word)
        ((word_zx:(8)word->(64)word) (x:(8)word))
        ((word:num->(64)word) 2149582850) in
    let (s:(64)word) =
        (word_and:(64)word->(64)word->(64)word) (f:(64)word)
        ((word:num->(64)word) 36578664720) in
    let (m:(64)word) =
        (word_mul:(64)word->(64)word->(64)word) (s:(64)word)
        ((word:num->(64)word) 4311810305) in
    let (l:(64)word) =
        (word_and:(64)word->(64)word->(64)word)
        ((word_ushr:(64)word->num->(64)word) (m:(64)word) 32)
        ((word:num->(64)word) 255) in
    (l:(64)word) =
    (word_zx:(8)word->(64)word)
    ((word_reversefields:num->(8)word->(8)word) 1 (x:(8)word)) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:byte.\n     let f = word_mul (word_zx x) (word 0x80200802:int64) in\n     let s = word_and f (word 0x0884422110) in\n     let m = word_mul s (word 0x0101010101) in\n     let l = word_and (word_ushr m 32) (word 0xFF) in\n     l = word_zx(word_reversefields 1 x)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Reversing bits 7..1 in a byte but leaving bit 0 unchanged.                *)
(* This looks ad-hoc but is relevant to ML-KEM standard bit reversal.        *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:551:0:__miz3_expression_551_0:0" {miz|!(x:(8)word).
    let (f:(64)word) =
        (word_mul:(64)word->(64)word->(64)word)
        ((word_zx:(8)word->(64)word) (x:(8)word))
        ((word:num->(64)word) 1074791425) in
    let (s:(64)word) =
        (word_and:(64)word->(64)word->(64)word) (f:(64)word)
        ((word:num->(64)word) 36578664465) in
    let (m:(64)word) =
        (word_mul:(64)word->(64)word->(64)word) (s:(64)word)
        ((word:num->(64)word) 4311810305) in
    let (l:(64)word) =
        (word_ushr:(64)word->num->(64)word) (m:(64)word) 32 in
    (word_zx:(64)word->(8)word) (l:(64)word) =
    (word_or:(8)word->(8)word->(8)word)
    ((word_and:(8)word->(8)word->(8)word) (x:(8)word)
    ((word:num->(8)word) 1))
    ((word_shl:(8)word->num->(8)word)
     ((word_zx:(7)word->(8)word)
     ((word_reversefields:num->(7)word->(7)word) 1
     ((word_zx:(8)word->(7)word)
     ((word_ushr:(8)word->num->(8)word) (x:(8)word) 1))))
    1) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!x:byte.\n     let f = word_mul (word_zx x) (word 0x40100401:int64) in\n     let s = word_and f (word 0x884422011) in\n     let m = word_mul s (word 0x0101010101) in\n     let l = word_ushr m 32 in\n     word_zx l =\n     word_or (word_and x (word 1))\n        (word_shl\n          (word_zx(word_reversefields 1 (word_zx (word_ushr x 1):7 word))) 1)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* A simple reciprocal multiplication example. This corresponds to the       *)
(* bounds for the "reduce32" function in the ML-DSA reference code:          *)
(* https://github.com/pq-crystals/kyber/blob/main/ref/reduce.c               *)
(* ------------------------------------------------------------------------- *)

(Miz3_inline.theorem "@binding:Examples/bitblast.ml:568:0:__miz3_expression_568_0:0" {miz|!(a:(32)word).
    let (ML_DSA_Q:int) = (int_of_num:num->int)8380417 in
    let (t:(32)word) =
        (word_ishr:(32)word->num->(32)word)
        ((word_add:(32)word->(32)word->(32)word) (a:(32)word)
        ((word_shl:(32)word->num->(32)word) ((word:num->(32)word) 1)
        22))
        23 in
    let (r:(32)word) =
        (word_sub:(32)word->(32)word->(32)word) (a:(32)word)
        ((word_mul:(32)word->(32)word->(32)word) (t:(32)word)
        ((iword:int->(32)word) (ML_DSA_Q:int))) in
    (int_lt:int->int->bool) ((ival:(32)word->int) (a:(32)word))
    ((int_of_num:num->int)2143289344)
    ==> (int_sub:int->int->int) ((ival:(32)word->int) (a:(32)word))
        ((int_mul:int->int->int) (ML_DSA_Q:int)
        ((ival:(32)word->int) (t:(32)word))) =
        (ival:(32)word->int) (r:(32)word) /\
        (int_le:int->int->bool)
        ((int_neg:int->int) ((int_of_num:num->int)6283009))
        ((ival:(32)word->int) (r:(32)word)) /\
        (int_le:int->int->bool) ((ival:(32)word->int) (r:(32)word))
        ((int_of_num:num->int)6283008) [1] by ACCEPT_TAC (BITBLAST
  (parse_term
     "!a:int32.\n    let ML_DSA_Q = &8380417 in\n    let t = word_ishr (word_add a (word_shl (word 1) 22)) 23 in\n    let r = word_sub a (word_mul t (iword ML_DSA_Q)) in\n    ival(a) < &0x7fc00000\n    ==> ival(a) - ML_DSA_Q * ival t = ival r /\\\n        --(&6283009) <= ival r /\\ ival r <= &6283008"));
|miz});;
