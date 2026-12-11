needs "Multivariate/vectors.ml";;

needs "Examples/solovay.ml";;

g `orthogonal (A - B) (C - B)
   ==> norm(C - A) pow 2 = norm(B - A) pow 2 + norm(C - B) pow 2`;;

e SOLOVAY_VECTOR_TAC;;
e(CONV_TAC REAL_RING);;

g`!x y:real^N. x dot y <= norm x * norm y`;;
e SOLOVAY_VECTOR_TAC;;

(**** Needs external SDP solver
needs "Examples/sos.ml";;

e(CONV_TAC REAL_SOS);;

let EXAMPLE_0 = prove
 (`!a x y:real^N. (y - x) dot (a - y) >= &0 ==> norm(y - a) <= norm(x - a)`,
  SOLOVAY_VECTOR_TAC THEN CONV_TAC REAL_SOS);;
****)

(*** Needs Rqe loaded

needs "Rqe/make.ml";;
let EXAMPLE_10 = prove
 (`!x:real^N y.
        x dot y > &0
        ==> ?u. &0 < u /\
                !v. &0 < v /\ v <= u ==> norm(v % y - x) < norm x`,
  SOLOVAY_VECTOR_TAC THEN
  W(fun (asl,w) -> MAP_EVERY (fun v -> SPEC_TAC(v,v)) (frees w)) THEN
  CONV_TAC REAL_QELIM_CONV);;

****)

let FORALL_3 = Miz3_inline.prove
 (`(!i. 1 <= i /\ i <= 3 ==> P i) <=> P 1 /\ P 2 /\ P 3`,
  ("@binding:Tutorial/Vectors.ml:38:4:FORALL_3:0", {miz|parameter P be num->bool;
(forall i. 1 <= i /\ i <= 3 ==> P i) <=> P 1 /\ P 2 /\ P 3 by MESON_TAC
  [ARITH_RULE
     `1 <= i /\ i <= 3 <=> (i = 1) \/ (i = 2) \/ (i = 3)`];
|miz}));;

let SUM_3 = Miz3_inline.prove
 (`!t. sum(1..3) t = t(1) + t(2) + t(3)`,
  ("@binding:Tutorial/Vectors.ml:42:4:SUM_3:0", {miz|forall t. sum (1..3) t = t 1 + t 2 + t 3
proof
  forall t.
      (if 1 <= SUC (SUC 1)
       then (if 1 <= SUC 1
             then sum (1..1) t + t (SUC 1)
             else sum (1..1) t) +
            t (SUC (SUC 1))
       else if 1 <= SUC 1 then sum (1..1) t + t (SUC 1) else sum (1..1) t) =
      t 1 + t (SUC 1) + t (SUC (SUC 1)) [sufficient] by REWRITE_TAC [SUM_SING_NUMSEG; ARITH; REAL_ADD_ASSOC];
qed by REWRITE_TAC
  [num_CONV `3`; num_CONV `2`; SUM_CLAUSES_NUMSEG], sufficient;
|miz}));;

let VECTOR_3 = Miz3_inline.prove
 (`(vector [x;y;z] :real^3)$1 = x /\
   (vector [x;y;z] :real^3)$2 = y /\
   (vector [x;y;z] :real^3)$3 = z`,
  ("@binding:Tutorial/Vectors.ml:47:4:VECTOR_3:0", {miz|parameter x y z be real;
(vector :(real)list->real^3) [x; y; z]$1 = x /\
(vector :(real)list->real^3) [x; y; z]$2 = y /\
(vector :(real)list->real^3) [x; y; z]$3 = z
proof
  EL 0 [x; y; z] = x /\ EL 1 [x; y; z] = y /\ EL 2 [x; y; z] = z [sufficient] by REWRITE_TAC
    [num_CONV `2`; num_CONV `1`; EL; HD; TL];
qed by SIMP_TAC [vector; LAMBDA_BETA; DIMINDEX_3; LENGTH; ARITH], sufficient;
|miz}));;

let DOT_VECTOR = Miz3_inline.prove
 (`(vector [x1;y1;z1] :real^3) dot (vector [x2;y2;z2]) =
       x1 * x2 + y1 * y2 + z1 * z2`,
  ("@binding:Tutorial/Vectors.ml:54:4:DOT_VECTOR:0", {miz|parameter x1 x2 y1 y2 z1 z2 be real;
(vector :(real)list->real^3) [x1; y1; z1] dot
(vector :(real)list->real^3) [x2; y2; z2] =
x1 * x2 + y1 * y2 + z1 * z2 by REWRITE_TAC [dot; DIMINDEX_3; SUM_3; VECTOR_3];
|miz}));;

let VECTOR_ZERO = Miz3_inline.prove
 (`(vector [x;y;z] :real^3 = vec 0) <=> x = &0 /\ y = &0 /\ z = &0`,
  ("@binding:Tutorial/Vectors.ml:59:4:VECTOR_ZERO:0", {miz|parameter x y z be real;
(vector :(real)list->real^3) [x; y; z] = vec 0 <=>
x = &0 /\ y = &0 /\ z = &0 by SIMP_TAC [CART_EQ; DIMINDEX_3; FORALL_3; VEC_COMPONENT; VECTOR_3; ARITH];
|miz}));;

let ORTHOGONAL_VECTOR = Miz3_inline.prove
 (`orthogonal (vector [x1;y1;z1] :real^3) (vector [x2;y2;z2]) =
        (x1 * x2 + y1 * y2 + z1 * z2 = &0)`,
  ("@binding:Tutorial/Vectors.ml:63:4:ORTHOGONAL_VECTOR:0", {miz|parameter x1 x2 y1 y2 z1 z2 be real;
(orthogonal :real^3->real^3->bool) (vector [x1; y1; z1])
(vector [x2; y2; z2]) <=>
x1 * x2 + y1 * y2 + z1 * z2 = &0 by REWRITE_TAC [orthogonal; DOT_VECTOR];
|miz}));;

parse_as_infix("cross",(20,"right"));;

let cross = new_definition
 `(a:real^3) cross (b:real^3) =
    vector [a$2 * b$3 - a$3 * b$2;
            a$3 * b$1 - a$1 * b$3;
            a$1 * b$2 - a$2 * b$1] :real^3`;;

let VEC3_TAC =
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FORALL_3; SUM_3; DIMINDEX_3; VECTOR_3;
           vector_add; vec; dot; cross; orthogonal; basis; ARITH] THEN
  CONV_TAC REAL_RING;;

let VEC3_RULE tm = prove(tm,VEC3_TAC);;

let ORTHOGONAL_CROSS = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:83:4:ORTHOGONAL_CROSS:0" {miz|!x y. (orthogonal (x cross y) x /\
orthogonal (x cross y) y /\
orthogonal x (x cross y) /\
orthogonal y (x cross y)) by VEC3_RULE;
|miz});;

let LEMMA_0 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:87:4:LEMMA_0:0" {miz|~((basis :num->real^3) 1 = vec 0) /\
~((basis :num->real^3) 2 = vec 0) /\
~((basis :num->real^3) 3 = vec 0) by VEC3_RULE;
|miz});;

let LEMMA_1 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:92:4:LEMMA_1:0" {miz|forall u v. u dot (u cross v) = &0 by VEC3_RULE;
|miz});;

let LEMMA_2 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:94:4:LEMMA_2:0" {miz|forall u v. v dot (u cross v) = &0 by VEC3_RULE;
|miz});;

let LEMMA_3 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:96:4:LEMMA_3:0" {miz|!(u:real^3). (vec 0 dot u = &0) by VEC3_RULE;
|miz});;

let LEMMA_4 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:98:4:LEMMA_4:0" {miz|!(u:real^3). (u dot vec 0 = &0) by VEC3_RULE;
|miz});;

let LEMMA_5 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:100:4:LEMMA_5:0" {miz|forall x. x cross x = vec 0 by VEC3_RULE;
|miz});;

let LEMMA_6 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:102:4:LEMMA_6:0" {miz|!u. (~(u = vec 0)
==> ~(u cross basis 1 = vec 0) \/
    ~(u cross basis 2 = vec 0) \/
    ~(u cross basis 3 = vec 0)) by VEC3_RULE;
|miz});;

let LEMMA_7 = (Miz3_inline.theorem "@binding:Tutorial/Vectors.ml:108:4:LEMMA_7:0" {miz|forall u v w. u cross v = vec 0 ==> u dot (v cross w) = &0 by VEC3_RULE;
|miz});;

let NORMAL_EXISTS = Miz3_inline.prove
 (`!u v:real^3. ?w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w`,
  ("@binding:Tutorial/Vectors.ml:111:4:NORMAL_EXISTS:0", {miz|!(u:real^3) v. (exists w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w)
proof
  let u v be real^3;
  cases;
  suppose u = vec 0 [case_hyp];
    cases;
    suppose v = vec 0 [case_hyp2];
      cases;
      suppose u cross v = vec 0 [case_hyp3];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp2, case_hyp3;
      suppose ~(u cross v = vec 0) [case_hyp4];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp2, case_hyp4;
    end;
    suppose ~(v = vec 0) [case_hyp5];
      cases;
      suppose u cross v = vec 0 [case_hyp6];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp5, case_hyp6;
      suppose ~(u cross v = vec 0) [case_hyp7];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp, case_hyp5, case_hyp7;
    end;
  end;
  suppose ~(u = vec 0) [case_hyp8];
    cases;
    suppose v = vec 0 [case_hyp9];
      cases;
      suppose u cross v = vec 0 [case_hyp10];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp9, case_hyp10;
      suppose ~(u cross v = vec 0) [case_hyp11];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp9, case_hyp11;
    end;
    suppose ~(v = vec 0) [case_hyp12];
      cases;
      suppose u cross v = vec 0 [case_hyp13];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp12, case_hyp13;
      suppose ~(u cross v = vec 0) [case_hyp14];
      qed by (ASM_REWRITE_TAC [orthogonal] THEN ASM_MESON_TAC
        [LEMMA_0; LEMMA_1; LEMMA_2; LEMMA_3; LEMMA_4; LEMMA_5; LEMMA_6; LEMMA_7]), case_hyp8, case_hyp12, case_hyp14;
    end;
  end;
end;
|miz}));;
