let EVEN_DIV_LEM = prove_by_refinement(
  `!set p q c d a n.
     (!x. a pow n * p x = c x * q x + d x) ==>
     a <> &0 ==>
     EVEN n ==>
       ((interpsign set q Zero) ==>
        (interpsign set d Neg)  ==>
         (interpsign set p Neg)) /\
       ((interpsign set q Zero) ==>
        (interpsign set d Pos)  ==>
         (interpsign set p Pos)) /\
       ((interpsign set q Zero) ==>
        (interpsign set d Zero)  ==>
         (interpsign set p Zero))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:1:4:EVEN_DIV_LEM:0", {miz|!(set':real->bool) (p:real->real) (q:real->real) 
    (c:real->real) (d:real->real) (a:real) 
    (n:num).
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (a:real) (n:num))
         ((p:real->real) (x:real)) =
         (real_add:real->real->real)
         ((real_mul:real->real->real) ((c:real->real) (x:real))
         ((q:real->real) (x:real)))
         ((d:real->real) (x:real)))
    ==> (a:real) <> (real_of_num:num->real)0
    ==> (EVEN:num->bool) (n:num)
    ==> ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Neg:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Neg:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Pos:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Pos:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Zero:sign)) [1]
proof
  !(set':real->bool) (a:real) (x:real) (n:num) 
      (c:real->real) (q:real->real) (d:real->real) 
      (p:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num)
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let set be real->bool;
    let a x be real;
    let n be num;
    let c q d p be real->real;
    assume (set:real->bool) (x:real) [3];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [4];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [5];
    assume (EVEN:num->bool) (n:num) [6];
    assume (a:real) <> (real_of_num:num->real)0 [7];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [8];
    (set:real->bool) (x:real)
    ==> ((set:real->bool) (x:real)
         ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
             ((real_of_num:num->real)0))
    ==> ((set:real->bool) (x:real)
         ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
    ==> (EVEN:num->bool) (n:num)
    ==> (a:real) <> (real_of_num:num->real)0
    ==> (real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((p:real->real) (x:real)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real->real) (x:real))
        ((q:real->real) (x:real)))
        ((d:real->real) (x:real))
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [9]
    proof
      assume (set:real->bool) (x:real) [10];
      assume (set:real->bool) (x:real)
             ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                 ((real_of_num:num->real)0) [11];
      assume (set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [12];
      assume (EVEN:num->bool) (n:num) [13];
      assume (a:real) <> (real_of_num:num->real)0 [14];
      assume (real_mul:real->real->real)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((p:real->real) (x:real)) =
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((c:real->real) (x:real))
             ((q:real->real) (x:real)))
             ((d:real->real) (x:real)) [15];
      (real_lt:real->real->bool) ((d:real->real) (x:real))
      ((real_of_num:num->real)0)
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [16]
      proof
        assume (real_lt:real->real->bool) ((d:real->real) (x:real))
               ((real_of_num:num->real)0) [17];
        assume (q:real->real) (x:real) = (real_of_num:num->real)0 [18];
        (EVEN:num->bool) (n:num)
        ==> (a:real) <> (real_of_num:num->real)0
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (d:real->real) (x:real)
        ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
            ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [19]
        proof
          assume (EVEN:num->bool) (n:num) [20];
          assume (a:real) <> (real_of_num:num->real)0 [21];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (d:real->real) (x:real) [22];
          (real_lt:real->real->bool) ((d:real->real) (x:real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [23]
          proof
            assume (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num)) [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_ODD_POW; real_gt]),22,21,20,24;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num))
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [26]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_pow:real->num->real) (a:real) (n:num)) [27];
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)) =
              (d:real->real) (x:real)
              ==> (a:real) <> (real_of_num:num->real)0
              ==> (EVEN:num->bool) (n:num)
              ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_pow:real->num->real) (a:real) (n:num))
              ==> (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)))
                  ((real_of_num:num->real)0) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),22,21,20,24,27;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)))
              ((real_of_num:num->real)0) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),22,21,20,24,27,28;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((p:real->real) (x:real))
              ==> (real_lt:real->real->bool)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [30]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((p:real->real) (x:real)) [31];
                assume (real_lt:real->real->bool)
                       ((real_pow:real->num->real) (a:real) (n:num))
                       ((real_of_num:num->real)0) [32];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (a:real) <> (real_of_num:num->real)0
                ==> (EVEN:num->bool) (n:num)
                ==> (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real) (a:real) (n:num))
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real))
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),22,21,20,24,27,32,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),22,21,20,24,27,32,31,33;
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((p:real->real) (x:real)) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) (a:real) (n:num)) /\
              (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),22,21,20,24,27,30;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),22,21,20,24,27,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),22,21,20,24,27,29,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < a pow n")),22,21,20,24,25,26;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),22,21,20,23;
        (real_lt:real->real->bool) ((d:real->real) (x:real))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),15,14,13,18,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),15,14,13,12,11,10,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),8,7,6,5,4,3,9;
  !(set':real->bool) (a:real) (x:real) (n:num) 
      (c:real->real) (q:real->real) (d:real->real) 
      (p:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num)
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [37]
  proof
    let set be real->bool;
    let a x be real;
    let n be num;
    let c q d p be real->real;
    assume (set:real->bool) (x:real) [38];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [39];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [40];
    assume (EVEN:num->bool) (n:num) [41];
    assume (a:real) <> (real_of_num:num->real)0 [42];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [43];
    (set:real->bool) (x:real)
    ==> ((set:real->bool) (x:real)
         ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
             ((real_of_num:num->real)0))
    ==> ((set:real->bool) (x:real)
         ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
    ==> (EVEN:num->bool) (n:num)
    ==> (a:real) <> (real_of_num:num->real)0
    ==> (real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((p:real->real) (x:real)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real->real) (x:real))
        ((q:real->real) (x:real)))
        ((d:real->real) (x:real))
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [44]
    proof
      assume (set:real->bool) (x:real) [45];
      assume (set:real->bool) (x:real)
             ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                 ((real_of_num:num->real)0) [46];
      assume (set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [47];
      assume (EVEN:num->bool) (n:num) [48];
      assume (a:real) <> (real_of_num:num->real)0 [49];
      assume (real_mul:real->real->real)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((p:real->real) (x:real)) =
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((c:real->real) (x:real))
             ((q:real->real) (x:real)))
             ((d:real->real) (x:real)) [50];
      (real_gt:real->real->bool) ((d:real->real) (x:real))
      ((real_of_num:num->real)0)
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0
      ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [51]
      proof
        assume (real_gt:real->real->bool) ((d:real->real) (x:real))
               ((real_of_num:num->real)0) [52];
        assume (q:real->real) (x:real) = (real_of_num:num->real)0 [53];
        (EVEN:num->bool) (n:num)
        ==> (a:real) <> (real_of_num:num->real)0
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (d:real->real) (x:real)
        ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
            ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [54]
        proof
          assume (EVEN:num->bool) (n:num) [55];
          assume (a:real) <> (real_of_num:num->real)0 [56];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (d:real->real) (x:real) [57];
          (real_gt:real->real->bool) ((d:real->real) (x:real))
          ((real_of_num:num->real)0)
          ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [58]
          proof
            assume (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [59];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num)) [60]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_ODD_POW; real_gt]),57,56,55,59;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num))
            ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [61]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_pow:real->num->real) (a:real) (n:num)) [62];
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)) =
              (d:real->real) (x:real)
              ==> (a:real) <> (real_of_num:num->real)0
              ==> (EVEN:num->bool) (n:num)
              ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_pow:real->num->real) (a:real) (n:num))
              ==> (real_gt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)))
                  ((real_of_num:num->real)0) [63]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),57,56,55,59,62;
              (real_gt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)))
              ((real_of_num:num->real)0) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),57,56,55,59,62,63;
              (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((p:real->real) (x:real)) [65]
              proof
                assume (real_lt:real->real->bool)
                       ((p:real->real) (x:real))
                       ((real_of_num:num->real)0) [66];
                assume (real_lt:real->real->bool)
                       ((real_pow:real->num->real) (a:real) (n:num))
                       ((real_of_num:num->real)0) [67];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (a:real) <> (real_of_num:num->real)0
                ==> (EVEN:num->bool) (n:num)
                ==> (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real) (a:real) (n:num))
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [68]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),57,56,55,59,62,67,66;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),57,56,55,59,62,67,66,68;
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) (a:real) (n:num)) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((p:real->real) (x:real))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((p:real->real) (x:real)) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),57,56,55,59,62,65;
              (real_gt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),57,56,55,59,62,69;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x > &0")),57,56,55,59,62,64,70;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < a pow n")),57,56,55,59,60,61;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),57,56,55,58;
        (real_gt:real->real->bool) ((d:real->real) (x:real))
        ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),50,49,48,53,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),50,49,48,53,52,71;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),50,49,48,47,46,45,51;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),43,42,41,40,39,38,44;
  !(set':real->bool) (a:real) (x:real) (n:num) 
      (c:real->real) (q:real->real) (d:real->real) 
      (p:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (d:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num)
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [72]
  proof
    let set be real->bool;
    let a x be real;
    let n be num;
    let c q d p be real->real;
    assume (set:real->bool) (x:real) [73];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (d:real->real) (x:real) = (real_of_num:num->real)0 [74];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [75];
    assume (EVEN:num->bool) (n:num) [76];
    assume (a:real) <> (real_of_num:num->real)0 [77];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [78];
    (set:real->bool) (x:real)
    ==> ((set:real->bool) (x:real)
         ==> (d:real->real) (x:real) = (real_of_num:num->real)0)
    ==> ((set:real->bool) (x:real)
         ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
    ==> (EVEN:num->bool) (n:num)
    ==> (a:real) <> (real_of_num:num->real)0
    ==> (real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((p:real->real) (x:real)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real->real) (x:real))
        ((q:real->real) (x:real)))
        ((d:real->real) (x:real))
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [79]
    proof
      assume (set:real->bool) (x:real) [80];
      assume (set:real->bool) (x:real)
             ==> (d:real->real) (x:real) = (real_of_num:num->real)0 [81];
      assume (set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [82];
      assume (EVEN:num->bool) (n:num) [83];
      assume (a:real) <> (real_of_num:num->real)0 [84];
      assume (real_mul:real->real->real)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((p:real->real) (x:real)) =
             (real_add:real->real->real)
             ((real_mul:real->real->real) ((c:real->real) (x:real))
             ((q:real->real) (x:real)))
             ((d:real->real) (x:real)) [85];
      (d:real->real) (x:real) = (real_of_num:num->real)0
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [86]
      proof
        assume (d:real->real) (x:real) = (real_of_num:num->real)0 [87];
        assume (q:real->real) (x:real) = (real_of_num:num->real)0 [88];
        (EVEN:num->bool) (n:num)
        ==> (a:real) <> (real_of_num:num->real)0
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (d:real->real) (x:real)
        ==> (d:real->real) (x:real) = (real_of_num:num->real)0
        ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [89]
        proof
          assume (EVEN:num->bool) (n:num) [90];
          assume (a:real) <> (real_of_num:num->real)0 [91];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (d:real->real) (x:real) [92];
          (d:real->real) (x:real) = (real_of_num:num->real)0
          ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [93]
          proof
            assume (d:real->real) (x:real) = (real_of_num:num->real)0 [94];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num)) [95]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_ODD_POW; real_gt]),92,91,90,94;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num))
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [96]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_pow:real->num->real) (a:real) (n:num)) [97];
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)) =
              (d:real->real) (x:real)
              ==> (a:real) <> (real_of_num:num->real)0
              ==> (EVEN:num->bool) (n:num)
              ==> (d:real->real) (x:real) = (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_pow:real->num->real) (a:real) (n:num))
              ==> (real_mul:real->real->real)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)) =
                  (real_of_num:num->real)0 [98]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),92,91,90,94,97;
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)) =
              (real_of_num:num->real)0 [99]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),92,91,90,94,97,98;
              (real_mul:real->real->real)
              ((real_pow:real->num->real) (a:real) (n:num))
              ((p:real->real) (x:real)) =
              (real_of_num:num->real)0
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [100]
              proof
                assume (real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                       ((p:real->real) (x:real)) =
                       (real_of_num:num->real)0 [101];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_LT_IMP_NZ]),92,91,90,94,97,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x = &0")),92,91,90,94,97,99,100;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < a pow n")),92,91,90,94,95,96;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),92,91,90,93;
        (d:real->real) (x:real) = (real_of_num:num->real)0
        ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [102]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),85,84,83,88,89;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),85,84,83,88,87,102;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),85,84,83,82,81,80,86;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),78,77,76,75,74,73,79;
  !(set':real->bool) (p:real->real) (q:real->real) 
      (c:real->real) (d:real->real) (a:real) 
      (n:num).
      (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (a:real) (n:num))
           ((p:real->real) (x:real)) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((c:real->real) (x:real))
           ((q:real->real) (x:real)))
           ((d:real->real) (x:real)))
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (EVEN:num->bool) (n:num)
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (d:real->real) (x:real) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [103]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,37,72;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),103;
|miz}))]);;

(* }}} *)

let GT_DIV_LEM = prove_by_refinement(
  `!set p q c d a n.
     (!x. a pow n * p x = c x * q x + d x) ==>
     a > &0 ==>
       ((interpsign set q Zero) ==>
        (interpsign set d Neg)  ==>
         (interpsign set p Neg)) /\
       ((interpsign set q Zero) ==>
        (interpsign set d Pos)  ==>
         (interpsign set p Pos)) /\
       ((interpsign set q Zero) ==>
        (interpsign set d Zero)  ==>
         (interpsign set p Zero))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:63:4:GT_DIV_LEM:0", {miz|!(set':real->bool) (p:real->real) (q:real->real) 
    (c:real->real) (d:real->real) (a:real) 
    (n:num).
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (a:real) (n:num))
         ((p:real->real) (x:real)) =
         (real_add:real->real->real)
         ((real_mul:real->real->real) ((c:real->real) (x:real))
         ((q:real->real) (x:real)))
         ((d:real->real) (x:real)))
    ==> (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Neg:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Neg:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Pos:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Pos:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (d:real->real)
             (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Zero:sign)) [1]
proof
  !(a:real) (n:num) (c:real->real) (q:real->real) 
      (d:real->real) (p:real->real) (set':real->bool).
      (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (d:real->real) (x:real) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [2]
  proof
    let a be real;
    let n be num;
    let c q d p be real->real;
    let set be real->bool;
    assume (real_gt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [4];
    (real_gt:real->real->bool)
    ((real_pow:real->num->real) (a:real) (n:num))
    ((real_of_num:num->real)0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),4,3;
    (real_gt:real->real->bool)
    ((real_pow:real->num->real) (a:real) (n:num))
    ((real_of_num:num->real)0)
    ==> ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (d:real->real) (x:real) =
                      (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0)) [6]
    proof
      assume (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0) [7];
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0))
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [8]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [9];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0) [10];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [11];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                 ((real_of_num:num->real)0))
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [12]
        proof
          assume (set:real->bool) (x:real) [13];
          assume (set:real->bool) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((d:real->real) (x:real))
                     ((real_of_num:num->real)0) [14];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [15];
          assume (real_gt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [16];
          assume (real_gt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [17];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [18];
          (real_lt:real->real->bool) ((d:real->real) (x:real))
          ((real_of_num:num->real)0)
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [19]
          proof
            assume (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [20];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [21];
            (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [22]
            proof
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [23];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [24];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [25];
              (real_lt:real->real->bool) ((d:real->real) (x:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [26]
              proof
                assume (real_lt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0) [27];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)))
                    ((real_of_num:num->real)0) [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),25,24,23,27;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),25,24,23,27,28;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real))
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [30]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((p:real->real) (x:real)) [31];
                  assume (real_lt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [32];
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)) =
                  (d:real->real) (x:real)
                  ==> (real_gt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real))
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),25,24,23,27,32,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),25,24,23,27,32,31,33;
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real)) \/
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) (a:real) (n:num)) /\
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),25,24,23,27,30;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),25,24,23,27,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),25,24,23,27,29,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),25,24,23,26;
            (real_lt:real->real->bool) ((d:real->real) (x:real))
            ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),18,17,16,21,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),18,17,16,21,20,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),18,17,16,15,14,13,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),4,3,7,11,10,9,12;
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_gt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0))
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [37]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [38];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_gt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0) [39];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [40];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                 ((real_of_num:num->real)0))
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [41]
        proof
          assume (set:real->bool) (x:real) [42];
          assume (set:real->bool) (x:real)
                 ==> (real_gt:real->real->bool)
                     ((d:real->real) (x:real))
                     ((real_of_num:num->real)0) [43];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [44];
          assume (real_gt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [45];
          assume (real_gt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [46];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [47];
          (real_gt:real->real->bool) ((d:real->real) (x:real))
          ((real_of_num:num->real)0)
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [48]
          proof
            assume (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [49];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [50];
            (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [51]
            proof
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [52];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [53];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [54];
              (real_gt:real->real->bool) ((d:real->real) (x:real))
              ((real_of_num:num->real)0)
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [55]
              proof
                assume (real_gt:real->real->bool)
                       ((d:real->real) (x:real))
                       ((real_of_num:num->real)0) [56];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)))
                    ((real_of_num:num->real)0) [57]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),54,53,52,56;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),54,53,52,56,57;
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [59]
                proof
                  assume (real_lt:real->real->bool)
                         ((p:real->real) (x:real))
                         ((real_of_num:num->real)0) [60];
                  assume (real_lt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [61];
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)) =
                  (d:real->real) (x:real)
                  ==> (real_gt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real)) [62]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),54,53,52,56,61,60;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),54,53,52,56,61,60,62;
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) \/
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) (a:real) (n:num)) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),54,53,52,56,59;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; real_gt]),54,53,52,56,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x > &0")),54,53,52,56,58,64;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),54,53,52,55;
            (real_gt:real->real->bool) ((d:real->real) (x:real))
            ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),47,46,45,50,51;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),47,46,45,50,49,65;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),47,46,45,44,43,42,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),4,3,7,40,39,38,41;
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (d:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [66]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [67];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (d:real->real) (x:real) =
                       (real_of_num:num->real)0 [68];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [69];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (d:real->real) (x:real) = (real_of_num:num->real)0)
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [70]
        proof
          assume (set:real->bool) (x:real) [71];
          assume (set:real->bool) (x:real)
                 ==> (d:real->real) (x:real) = (real_of_num:num->real)0 [72];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [73];
          assume (real_gt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [74];
          assume (real_gt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [75];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [76];
          (d:real->real) (x:real) = (real_of_num:num->real)0
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [77]
          proof
            assume (d:real->real) (x:real) = (real_of_num:num->real)0 [78];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [79];
            (real_gt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (d:real->real) (x:real) = (real_of_num:num->real)0
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [80]
            proof
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [81];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [82];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [83];
              (d:real->real) (x:real) = (real_of_num:num->real)0
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [84]
              proof
                assume (d:real->real) (x:real) =
                       (real_of_num:num->real)0 [85];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (d:real->real) (x:real) = (real_of_num:num->real)0
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (real_of_num:num->real)0 [86]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),83,82,81,85;
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_of_num:num->real)0 [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),83,82,81,85,86;
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [88]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),83,82,81,85;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x = &0")),83,82,81,85,87,88;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),83,82,81,84;
            (d:real->real) (x:real) = (real_of_num:num->real)0
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [89]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),76,75,74,79,80;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),76,75,74,79,78,89;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),76,75,74,73,72,71,77;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),4,3,7,69,68,67,70;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),4,3,7,8,37,66;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "a pow n > &0")),4,3,5,6;
  !(set':real->bool) (p:real->real) (q:real->real) 
      (c:real->real) (d:real->real) (a:real) 
      (n:num).
      (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (a:real) (n:num))
           ((p:real->real) (x:real)) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((c:real->real) (x:real))
           ((q:real->real) (x:real)))
           ((d:real->real) (x:real)))
      ==> (real_gt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (d:real->real) (x:real) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [90]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT_N 9 STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),90;
|miz}))]);;
(* }}} *)

let NEG_ODD_LEM = prove_by_refinement(
  `!set p q c d a n.
     (!x. a pow n * p x = c x * q x + d x) ==>
     a < &0 ==>
     ODD n ==>
       ((interpsign set q Zero) ==>
        (interpsign set (\x. -- d x) Neg)  ==>
         (interpsign set p Neg)) /\
       ((interpsign set q Zero) ==>
        (interpsign set (\x. -- d x) Pos)  ==>
         (interpsign set p Pos)) /\
       ((interpsign set q Zero) ==>
        (interpsign set (\x. -- d x) Zero)  ==>
         (interpsign set p Zero))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:116:4:NEG_ODD_LEM:0", {miz|!(set':real->bool) (p:real->real) (q:real->real) 
    (c:real->real) (d:real->real) (a:real) 
    (n:num).
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (a:real) (n:num))
         ((p:real->real) (x:real)) =
         (real_add:real->real->real)
         ((real_mul:real->real->real) ((c:real->real) (x:real))
         ((q:real->real) (x:real)))
         ((d:real->real) (x:real)))
    ==> (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> (ODD:num->bool) (n:num)
    ==> ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_neg:real->real) ((d:real->real) (x:real)))
             (Neg:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Neg:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_neg:real->real) ((d:real->real) (x:real)))
             (Pos:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Pos:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_neg:real->real) ((d:real->real) (x:real)))
             (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Zero:sign)) [1]
proof
  !(a:real) (n:num) (c:real->real) (q:real->real) 
      (d:real->real) (p:real->real) (set':real->bool).
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_neg:real->real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_neg:real->real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [2]
  proof
    let a be real;
    let n be num;
    let c q d p be real->real;
    let set be real->bool;
    assume (ODD:num->bool) (n:num) [3];
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [4];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [5];
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) (a:real) (n:num))
    ((real_of_num:num->real)0) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PARITY_POW_LT; real_gt]),5,4,3;
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) (a:real) (n:num))
    ((real_of_num:num->real)0)
    ==> ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((real_neg:real->real) ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((real_neg:real->real) ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                      (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0)) [7]
    proof
      assume (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0) [8];
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0))
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [9]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [10];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [11];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [12];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (real_lt:real->real->bool)
                 ((real_neg:real->real) ((d:real->real) (x:real)))
                 ((real_of_num:num->real)0))
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (ODD:num->bool) (n:num)
        ==> (real_lt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
            ((real_of_num:num->real)0) [13]
        proof
          assume (set:real->bool) (x:real) [14];
          assume (set:real->bool) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_neg:real->real) ((d:real->real) (x:real)))
                     ((real_of_num:num->real)0) [15];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [16];
          assume (real_lt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [17];
          assume (ODD:num->bool) (n:num) [18];
          assume (real_lt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [19];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [20];
          (real_lt:real->real->bool)
          ((real_neg:real->real) ((d:real->real) (x:real)))
          ((real_of_num:num->real)0)
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
              ((real_of_num:num->real)0) [21]
          proof
            assume (real_lt:real->real->bool)
                   ((real_neg:real->real) ((d:real->real) (x:real)))
                   ((real_of_num:num->real)0) [22];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [23];
            (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (real_lt:real->real->bool)
                ((real_neg:real->real) ((d:real->real) (x:real)))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [24]
            proof
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [25];
              assume (ODD:num->bool) (n:num) [26];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [27];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [28];
              (real_lt:real->real->bool)
              ((real_neg:real->real) ((d:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [29]
              proof
                assume (real_lt:real->real->bool)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [30];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_neg:real->real) ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)))
                    ((real_of_num:num->real)0) [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),28,27,26,25,30;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),28,27,26,25,30,31;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real) (a:real) (n:num))
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [33]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((p:real->real) (x:real)) [34];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_pow:real->num->real) (a:real) (n:num)) [35];
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)) =
                  (d:real->real) (x:real)
                  ==> (real_lt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0)
                  ==> (ODD:num->bool) (n:num)
                  ==> (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_neg:real->real) ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real))
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [36]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),28,27,26,25,30,35,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),28,27,26,25,30,35,34,36;
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) \/
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) (a:real) (n:num)) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real))
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),28,27,26,25,30,33;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),28,27,26,25,30,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x > &0")),28,27,26,25,30,32,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),28,27,26,25,29;
            (real_lt:real->real->bool)
            ((real_neg:real->real) ((d:real->real) (x:real)))
            ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),20,19,18,17,23,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),20,19,18,17,23,22,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),20,19,18,17,16,15,14,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,4,3,8,12,11,10,13;
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real))))
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((p:real->real) (x:real)) [40]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [41];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real))) [42];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [43];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_neg:real->real) ((d:real->real) (x:real))))
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (ODD:num->bool) (n:num)
        ==> (real_lt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((p:real->real) (x:real)) [44]
        proof
          assume (set:real->bool) (x:real) [45];
          assume (set:real->bool) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_neg:real->real) ((d:real->real) (x:real))) [46];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [47];
          assume (real_lt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [48];
          assume (ODD:num->bool) (n:num) [49];
          assume (real_lt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [50];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [51];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) ((d:real->real) (x:real)))
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((p:real->real) (x:real)) [52]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_neg:real->real) ((d:real->real) (x:real))) [53];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [54];
            (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_neg:real->real) ((d:real->real) (x:real)))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real)) [55]
            proof
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [56];
              assume (ODD:num->bool) (n:num) [57];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [58];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [59];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) ((d:real->real) (x:real)))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((p:real->real) (x:real)) [60]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_neg:real->real)
                       ((d:real->real) (x:real))) [61];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_neg:real->real) ((d:real->real) (x:real)))
                ==> (real_lt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)))
                    ((real_of_num:num->real)0) [62]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),59,58,57,56,61;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),59,58,57,56,61,62;
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real) (a:real) (n:num))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [64]
                proof
                  assume (real_lt:real->real->bool)
                         ((p:real->real) (x:real))
                         ((real_of_num:num->real)0) [65];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_pow:real->num->real) (a:real) (n:num)) [66];
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (a:real) (n:num))
                  ((p:real->real) (x:real)) =
                  (d:real->real) (x:real)
                  ==> (real_lt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0)
                  ==> (ODD:num->bool) (n:num)
                  ==> (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_neg:real->real) ((d:real->real) (x:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real)) [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),59,58,57,56,61,66,65;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),59,58,57,56,61,66,65,67;
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real)) \/
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) (a:real) (n:num)) /\
                (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),59,58,57,56,61,64;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),59,58,57,56,61,68;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),59,58,57,56,61,63,69;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),59,58,57,56,60;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real) ((d:real->real) (x:real)))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((p:real->real) (x:real)) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),51,50,49,48,54,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),51,50,49,48,54,53,70;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),51,50,49,48,47,46,45,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,4,3,8,43,42,41,44;
      !(x:real).
          (set:real->bool) (x:real)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                       (real_of_num:num->real)0)
          ==> (!(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0)
          ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [71]
      proof
        let x be real;
        assume (set:real->bool) (x:real) [72];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                       (real_of_num:num->real)0 [73];
        assume !(x:real).
                   (set:real->bool) (x:real)
                   ==> (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [74];
        (set:real->bool) (x:real)
        ==> ((set:real->bool) (x:real)
             ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                 (real_of_num:num->real)0)
        ==> ((set:real->bool) (x:real)
             ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
        ==> (ODD:num->bool) (n:num)
        ==> (real_lt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((p:real->real) (x:real)) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) ((c:real->real) (x:real))
            ((q:real->real) (x:real)))
            ((d:real->real) (x:real))
        ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [75]
        proof
          assume (set:real->bool) (x:real) [76];
          assume (set:real->bool) (x:real)
                 ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                     (real_of_num:num->real)0 [77];
          assume (set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [78];
          assume (real_lt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [79];
          assume (ODD:num->bool) (n:num) [80];
          assume (real_lt:real->real->bool) (a:real)
                 ((real_of_num:num->real)0) [81];
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((p:real->real) (x:real)) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real) ((c:real->real) (x:real))
                 ((q:real->real) (x:real)))
                 ((d:real->real) (x:real)) [82];
          (real_neg:real->real) ((d:real->real) (x:real)) =
          (real_of_num:num->real)0
          ==> (q:real->real) (x:real) = (real_of_num:num->real)0
          ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [83]
          proof
            assume (real_neg:real->real) ((d:real->real) (x:real)) =
                   (real_of_num:num->real)0 [84];
            assume (q:real->real) (x:real) = (real_of_num:num->real)0 [85];
            (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
            ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                (real_of_num:num->real)0
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [86]
            proof
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [87];
              assume (ODD:num->bool) (n:num) [88];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [89];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (d:real->real) (x:real) [90];
              (real_neg:real->real) ((d:real->real) (x:real)) =
              (real_of_num:num->real)0
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [91]
              proof
                assume (real_neg:real->real) ((d:real->real) (x:real)) =
                       (real_of_num:num->real)0 [92];
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (d:real->real) (x:real)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)
                ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                    (real_of_num:num->real)0
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (real_of_num:num->real)0 [93]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),90,89,88,87,92;
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_of_num:num->real)0 [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),90,89,88,87,92,93;
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [95]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),90,89,88,87,92;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x = &0")),90,89,88,87,92,94,95;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),90,89,88,87,91;
            (real_neg:real->real) ((d:real->real) (x:real)) =
            (real_of_num:num->real)0
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),82,81,80,79,85,86;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),82,81,80,79,85,84,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),82,81,80,79,78,77,76,83;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,4,3,8,74,73,72,75;
      ((!(x:real).
            (set:real->bool) (x:real)
            ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((real_neg:real->real) ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0))
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0))) /\
      ((!(x:real).
            (set:real->bool) (x:real)
            ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_neg:real->real) ((d:real->real) (x:real))))
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((p:real->real) (x:real)))) /\
      ((!(x:real).
            (set:real->bool) (x:real)
            ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                    (real_of_num:num->real)0)
       ==> (!(x:real).
                (set:real->bool) (x:real)
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0)) [97]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT STRIP_TAC),5,4,3,8,9,40,71;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REAL_SIMP_TAC),5,4,3,8,97;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "a pow n < &0")),5,4,3,6,7;
  !(set':real->bool) (p:real->real) (q:real->real) 
      (c:real->real) (d:real->real) (a:real) 
      (n:num).
      (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (a:real) (n:num))
           ((p:real->real) (x:real)) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((c:real->real) (x:real))
           ((q:real->real) (x:real)))
           ((d:real->real) (x:real)))
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> (ODD:num->bool) (n:num)
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_neg:real->real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_neg:real->real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_neg:real->real) ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [98]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT_N 10 STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; POLY_NEG]),98;
|miz}))]);;
(* }}} *)

let NEQ_ODD_LEM = prove_by_refinement(
  `!set p q c d a n.
     (!x. a pow n * p x = c x * q x + d x) ==>
     a <> &0 ==>
     ODD n ==>
       ((interpsign set q Zero) ==>
        (interpsign set (\x. a * d x) Neg)  ==>
         (interpsign set p Neg)) /\
       ((interpsign set q Zero) ==>
        (interpsign set (\x. a * d x) Pos)  ==>
         (interpsign set p Pos)) /\
       ((interpsign set q Zero) ==>
        (interpsign set (\x. a * d x) Zero)  ==>
         (interpsign set p Zero))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:171:4:NEQ_ODD_LEM:0", {miz|!(set':real->bool) (p:real->real) (q:real->real) 
    (c:real->real) (d:real->real) (a:real) 
    (n:num).
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (a:real) (n:num))
         ((p:real->real) (x:real)) =
         (real_add:real->real->real)
         ((real_mul:real->real->real) ((c:real->real) (x:real))
         ((q:real->real) (x:real)))
         ((d:real->real) (x:real)))
    ==> (a:real) <> (real_of_num:num->real)0
    ==> (ODD:num->bool) (n:num)
    ==> ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Neg:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Neg:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Pos:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Pos:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (q:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (p:real->real)
             (Zero:sign)) [1]
proof
  !(n:num) (c:real->real) (q:real->real) 
      (d:real->real) (p:real->real) (a:real) 
      (set':real->bool).
      (ODD:num->bool) (n:num)
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)))
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [2]
  proof
    let n be num;
    let c q d p be real->real;
    let a be real;
    let set be real->bool;
    assume (ODD:num->bool) (n:num) [3];
    assume (a:real) <> (real_of_num:num->real)0 [4];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((p:real->real) (x:real)) =
               (real_add:real->real->real)
               ((real_mul:real->real->real) ((c:real->real) (x:real))
               ((q:real->real) (x:real)))
               ((d:real->real) (x:real)) [5];
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (a:real) = (real_of_num:num->real)0 [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),5,4,3;
    (ODD:num->bool) (n:num)
    ==> ~((a:real) = (real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
        (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
        (a:real) = (real_of_num:num->real)0
    ==> ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)) =
                      (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0)) [7]
    proof
      assume (ODD:num->bool) (n:num) [8];
      assume ~((a:real) = (real_of_num:num->real)0) [9];
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [10]
      proof
        assume (real_lt:real->real->bool) (a:real)
               ((real_of_num:num->real)0) [11];
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0) [12]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (ASM_MESON_TAC [PARITY_POW_LT]),5,9,8,11;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0)
        ==> ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_lt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0))
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0))) /\
            ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_gt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0))
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_gt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0))) /\
            ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)) =
                          (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (p:real->real) (x:real) =
                          (real_of_num:num->real)0)) [13]
        proof
          assume (real_lt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [14];
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0))
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [15]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [16];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [17];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [18];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)))
                     ((real_of_num:num->real)0))
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [19]
            proof
              assume (set:real->bool) (x:real) [20];
              assume (set:real->bool) (x:real)
                     ==> (real_lt:real->real->bool)
                         ((real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)))
                         ((real_of_num:num->real)0) [21];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [22];
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [23];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [24];
              assume (ODD:num->bool) (n:num) [25];
              assume ~((a:real) = (real_of_num:num->real)0) [26];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [27];
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [28]
              proof
                assume (real_lt:real->real->bool)
                       ((real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [29];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [30];
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_lt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [31]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [32];
                  assume (real_lt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [33];
                  assume (ODD:num->bool) (n:num) [34];
                  assume ~((a:real) = (real_of_num:num->real)0) [35];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [36];
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [37]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [38];
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((d:real->real) (x:real)) [39]
                    proof
                      assume (real_lt:real->real->bool)
                             ((d:real->real) (x:real))
                             ((real_of_num:num->real)0) [40];
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (a:real) [41];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real)) [42]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),36,35,34,33,32,41,40;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),36,35,34,33,32,41,40,42;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real)) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (a:real) /\
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((d:real->real) (x:real)) [43]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REPEAT STRIP_TAC),36,35,34,33,32,39;
                    (real_lt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                    ==> (real_gt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [44]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (ASM_REWRITE_TAC [real_gt; REAL_MUL_LT]),36,35,34,33,32,43;
                    (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) [45]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),36,35,34,33,32,38,44;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real))
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) [46]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((d:real->real) (x:real)) [47];
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [48]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((d:real->real) (x:real)) [49];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real) (a:real)
                             (n:num))
                            ((p:real->real) (x:real))) [50]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] (REAL_ARITH_TAC),36,35,34,33,32,49;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real))) [51]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),36,35,34,33,32,49,50;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [52]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((p:real->real) (x:real)) [53];
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_pow:real->num->real) (a:real)
                                 (n:num)) [54];
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((p:real->real) (x:real)) =
                          (d:real->real) (x:real)
                          ==> ~((a:real) = (real_of_num:num->real)0)
                          ==> (ODD:num->bool) (n:num)
                          ==> (real_lt:real->real->bool) (a:real)
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((d:real->real) (x:real))
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((p:real->real) (x:real))
                          ==> (real_lt:real->real->bool)
                              ((p:real->real) (x:real))
                              ((real_of_num:num->real)0) [55]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),36,35,34,33,32,49,54,53;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),36,35,34,33,32,49,54,53,55;
                        (real_lt:real->real->bool)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((real_of_num:num->real)0) /\
                        (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) \/
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_pow:real->num->real) (a:real) (n:num)) /\
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [56]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (REPEAT STRIP_TAC),36,35,34,33,32,49,52;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [57]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT]),36,35,34,33,32,49,56;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "&0 < a pow n * p x")),36,35,34,33,32,49,51,57;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [58]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((d:real->real) (x:real)) [59];
                        assume (real_lt:real->real->bool)
                               ((d:real->real) (x:real))
                               ((real_of_num:num->real)0) [60];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (a:real) [61];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [62]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),36,35,34,33,32,61,60,59;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),36,35,34,33,32,61,60,59,62;
                      (real_lt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((d:real->real) (x:real)) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (a:real) /\
                      (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [63]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (REPEAT STRIP_TAC),36,35,34,33,32,48,58;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [64]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),36,35,34,33,32,63;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),36,35,34,33,32,38,47,48;
                    (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) [65]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),36,35,34,33,32,38,46;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x > &0")),36,35,34,33,32,38,45,65;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),36,35,34,33,32,37;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [66]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),27,26,25,24,23,30,31;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),27,26,25,24,23,30,29,66;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),27,26,25,24,23,22,21,20,28;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,11,14,18,17,16,19;
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0))
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [67]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [68];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [69];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [70];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_gt:real->real->bool)
                     ((real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)))
                     ((real_of_num:num->real)0))
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [71]
            proof
              assume (set:real->bool) (x:real) [72];
              assume (set:real->bool) (x:real)
                     ==> (real_gt:real->real->bool)
                         ((real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)))
                         ((real_of_num:num->real)0) [73];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [74];
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [75];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [76];
              assume (ODD:num->bool) (n:num) [77];
              assume ~((a:real) = (real_of_num:num->real)0) [78];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [79];
              (real_gt:real->real->bool)
              ((real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [80]
              proof
                assume (real_gt:real->real->bool)
                       ((real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [81];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [82];
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_gt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [83]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [84];
                  assume (real_lt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [85];
                  assume (ODD:num->bool) (n:num) [86];
                  assume ~((a:real) = (real_of_num:num->real)0) [87];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [88];
                  (real_gt:real->real->bool)
                  ((real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [89]
                  proof
                    assume (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [90];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [91]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((d:real->real) (x:real)) [92];
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (a:real) [93];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real) (a:real)
                           (n:num))
                          ((p:real->real) (x:real)))
                          ((real_of_num:num->real)0) [94]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),88,87,86,85,84,93,92;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0) [95]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),88,87,86,85,84,93,92,94;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0) [96]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((p:real->real) (x:real)) [97];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0) [98]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),88,87,86,85,84,93,92,97;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),88,87,86,85,84,93,92,97,98;
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_pow:real->num->real) (a:real) (n:num))
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0) [99]
                      proof
                        assume (real_lt:real->real->bool)
                               ((p:real->real) (x:real))
                               ((real_of_num:num->real)0) [100];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_pow:real->num->real) (a:real)
                               (n:num)) [101];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0) [102]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),88,87,86,85,84,93,92,101,100;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),88,87,86,85,84,93,92,101,100,102;
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real)) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num)) /\
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0) [103]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),88,87,86,85,84,93,92,96,99;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0) [104]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),88,87,86,85,84,93,92,103;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),88,87,86,85,84,93,92,95,104;
                    (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (a:real) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real))
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [105]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REPEAT STRIP_TAC),88,87,86,85,84,91;
                    (real_gt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [106]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; real_gt]),88,87,86,85,84,105;
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) [107]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),88,87,86,85,84,90,106;
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) [108]
                    proof
                      assume (real_lt:real->real->bool)
                             ((d:real->real) (x:real))
                             ((real_of_num:num->real)0) [109];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real) (a:real)
                           (n:num))
                          ((p:real->real) (x:real)))
                          ((real_of_num:num->real)0) [110]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),88,87,86,85,84,90,109;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0) [111]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),88,87,86,85,84,90,109,110;
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_pow:real->num->real) (a:real) (n:num))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((p:real->real) (x:real)) [112]
                      proof
                        assume (real_lt:real->real->bool)
                               ((p:real->real) (x:real))
                               ((real_of_num:num->real)0) [113];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_pow:real->num->real) (a:real)
                               (n:num)) [114];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_mul:real->real->real) (a:real)
                            ((d:real->real) (x:real)))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((p:real->real) (x:real)) [115]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),88,87,86,85,84,90,109,114,113;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),88,87,86,85,84,90,109,114,113,115;
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real)) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num)) /\
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((p:real->real) (x:real)) [116]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),88,87,86,85,84,90,109,112;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [117]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),88,87,86,85,84,90,109,116;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),88,87,86,85,84,90,109,111,117;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x < &0")),88,87,86,85,84,90,107,108;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),88,87,86,85,84,89;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [118]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),79,78,77,76,75,82,83;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),79,78,77,76,75,82,81,118;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),79,78,77,76,75,74,73,72,80;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,11,14,70,69,68,71;
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [119]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [120];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0 [121];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [122];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)) =
                     (real_of_num:num->real)0)
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [123]
            proof
              assume (set:real->bool) (x:real) [124];
              assume (set:real->bool) (x:real)
                     ==> (real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)) =
                         (real_of_num:num->real)0 [125];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [126];
              assume (real_lt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [127];
              assume (real_lt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [128];
              assume (ODD:num->bool) (n:num) [129];
              assume ~((a:real) = (real_of_num:num->real)0) [130];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [131];
              (real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)) =
              (real_of_num:num->real)0
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [132]
              proof
                assume (real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)) =
                       (real_of_num:num->real)0 [133];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [134];
                (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)) =
                    (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [135]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [136];
                  assume (real_lt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [137];
                  assume (ODD:num->bool) (n:num) [138];
                  assume ~((a:real) = (real_of_num:num->real)0) [139];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [140];
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)) =
                  (real_of_num:num->real)0
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0 [141]
                  proof
                    assume (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0 [142];
                    (d:real->real) (x:real) = (real_of_num:num->real)0 [143]
                      by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),140,139,138,137,136,142;
                    (d:real->real) (x:real) = (real_of_num:num->real)0
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0 [144]
                    proof
                      assume (d:real->real) (x:real) =
                             (real_of_num:num->real)0 [145];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)) =
                          (real_of_num:num->real)0
                      ==> (d:real->real) (x:real) =
                          (real_of_num:num->real)0
                      ==> (real_mul:real->real->real)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((p:real->real) (x:real)) =
                          (real_of_num:num->real)0 [146]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),140,139,138,137,136,142,145;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (real_of_num:num->real)0 [147]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),140,139,138,137,136,142,145,146;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (real_of_num:num->real)0
                      ==> (p:real->real) (x:real) =
                          (real_of_num:num->real)0 [148]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),140,139,138,137,136,142,145;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x = &0")),140,139,138,137,136,142,145,147,148;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x = &0")),140,139,138,137,136,142,143,144;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),140,139,138,137,136,141;
                (real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)) =
                (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [149]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),131,130,129,128,127,134,135;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),131,130,129,128,127,134,133,149;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),131,130,129,128,127,126,125,124,132;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,11,14,122,121,120,123;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 3 (REPEAT STRIP_TAC),5,9,8,11,14,15,67,119;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 2 (CLAIM (parse_term "a pow n < &0")),5,9,8,11,12,13;
      (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [150]
      proof
        assume (real_gt:real->real->bool) (a:real)
               ((real_of_num:num->real)0) [151];
        (real_gt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0) [152]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (ASM_MESON_TAC [EVEN_ODD_POW; NEQ; real_gt]),5,9,8,151;
        (real_gt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0)
        ==> ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_lt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0))
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0))) /\
            ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_gt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0))
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_gt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0))) /\
            ((!(x:real).
                  (set:real->bool) (x:real)
                  ==> (q:real->real) (x:real) =
                      (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)) =
                          (real_of_num:num->real)0)
             ==> (!(x:real).
                      (set:real->bool) (x:real)
                      ==> (p:real->real) (x:real) =
                          (real_of_num:num->real)0)) [153]
        proof
          assume (real_gt:real->real->bool)
                 ((real_pow:real->num->real) (a:real) (n:num))
                 ((real_of_num:num->real)0) [154];
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0))
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [155]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [156];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [157];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [158];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)))
                     ((real_of_num:num->real)0))
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [159]
            proof
              assume (set:real->bool) (x:real) [160];
              assume (set:real->bool) (x:real)
                     ==> (real_lt:real->real->bool)
                         ((real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)))
                         ((real_of_num:num->real)0) [161];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [162];
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [163];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [164];
              assume (ODD:num->bool) (n:num) [165];
              assume ~((a:real) = (real_of_num:num->real)0) [166];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [167];
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [168]
              proof
                assume (real_lt:real->real->bool)
                       ((real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [169];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [170];
                (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_lt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [171]
                proof
                  assume (real_gt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [172];
                  assume (real_gt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [173];
                  assume (ODD:num->bool) (n:num) [174];
                  assume ~((a:real) = (real_of_num:num->real)0) [175];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [176];
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [177]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [178];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real))
                    ==> (real_lt:real->real->bool) (a:real)
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [179]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((d:real->real) (x:real)) [180];
                      assume (real_lt:real->real->bool) (a:real)
                             ((real_of_num:num->real)0) [181];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_gt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0) [182]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),176,175,174,173,172,181,180;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),176,175,174,173,172,181,180,182;
                    (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real)) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (a:real) /\
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [183]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REPEAT STRIP_TAC),176,175,174,173,172,179;
                    (real_lt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [184]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (ASM_REWRITE_TAC [real_gt; REAL_MUL_LT]),176,175,174,173,172,183;
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) [185]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),176,175,174,173,172,178,184;
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) [186]
                    proof
                      assume (real_lt:real->real->bool)
                             ((d:real->real) (x:real))
                             ((real_of_num:num->real)0) [187];
                      (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real))
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [188]
                      proof
                        assume (real_lt:real->real->bool)
                               ((d:real->real) (x:real))
                               ((real_of_num:num->real)0) [189];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((d:real->real) (x:real)) [190];
                        assume (real_lt:real->real->bool) (a:real)
                               ((real_of_num:num->real)0) [191];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_gt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real) (a:real)
                             (n:num))
                            ((p:real->real) (x:real)))
                            ((real_of_num:num->real)0) [192]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),176,175,174,173,172,191,190,189;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)))
                        ((real_of_num:num->real)0) [193]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),176,175,174,173,172,191,190,189,192;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [194]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((p:real->real) (x:real)) [195];
                          assume (real_lt:real->real->bool)
                                 ((real_pow:real->num->real) (a:real)
                                 (n:num))
                                 ((real_of_num:num->real)0) [196];
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((p:real->real) (x:real)) =
                          (d:real->real) (x:real)
                          ==> ~((a:real) = (real_of_num:num->real)0)
                          ==> (ODD:num->bool) (n:num)
                          ==> (real_gt:real->real->bool) (a:real)
                              ((real_of_num:num->real)0)
                          ==> (real_gt:real->real->bool)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool) (a:real)
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((d:real->real) (x:real))
                          ==> (real_lt:real->real->bool)
                              ((d:real->real) (x:real))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((p:real->real) (x:real))
                          ==> (real_lt:real->real->bool)
                              ((p:real->real) (x:real))
                              ((real_of_num:num->real)0) [197]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),176,175,174,173,172,191,190,189,196,195;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),176,175,174,173,172,191,190,189,196,195,197;
                        (real_lt:real->real->bool)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((real_of_num:num->real)0) /\
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real)) \/
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_pow:real->num->real) (a:real) (n:num)) /\
                        (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [198]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),176,175,174,173,172,191,190,189,194;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [199]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),176,175,174,173,172,191,190,189,198;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),176,175,174,173,172,191,190,189,193,199;
                      (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [200]
                      proof
                        assume (real_lt:real->real->bool)
                               ((d:real->real) (x:real))
                               ((real_of_num:num->real)0) [201];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (a:real) [202];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_gt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real) (a:real)
                             (n:num))
                            ((p:real->real) (x:real)))
                            ((real_of_num:num->real)0) [203]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),176,175,174,173,172,202,201;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)))
                        ((real_of_num:num->real)0) [204]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),176,175,174,173,172,202,201,203;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [205]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((p:real->real) (x:real)) [206];
                          assume (real_lt:real->real->bool)
                                 ((real_pow:real->num->real) (a:real)
                                 (n:num))
                                 ((real_of_num:num->real)0) [207];
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((p:real->real) (x:real)) =
                          (d:real->real) (x:real)
                          ==> ~((a:real) = (real_of_num:num->real)0)
                          ==> (ODD:num->bool) (n:num)
                          ==> (real_gt:real->real->bool) (a:real)
                              ((real_of_num:num->real)0)
                          ==> (real_gt:real->real->bool)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (a:real)
                          ==> (real_lt:real->real->bool)
                              ((d:real->real) (x:real))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_pow:real->num->real) (a:real)
                              (n:num))
                              ((real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((p:real->real) (x:real))
                          ==> (real_lt:real->real->bool)
                              ((p:real->real) (x:real))
                              ((real_of_num:num->real)0) [208]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),176,175,174,173,172,202,201,207,206;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),176,175,174,173,172,202,201,207,206,208;
                        (real_lt:real->real->bool)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((real_of_num:num->real)0) /\
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((p:real->real) (x:real)) \/
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_pow:real->num->real) (a:real) (n:num)) /\
                        (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [209]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),176,175,174,173,172,202,201,205;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0) [210]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),176,175,174,173,172,202,201,209;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),176,175,174,173,172,202,201,204,210;
                      (real_lt:real->real->bool) (a:real)
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((d:real->real) (x:real)) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (a:real) /\
                      (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [211]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (REPEAT STRIP_TAC),176,175,174,173,172,188,200;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [212]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),176,175,174,173,172,211;
                      (real_lt:real->real->bool)
                      ((d:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [213]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),176,175,174,173,172,178,212;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),176,175,174,173,172,178,187,213;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x < &0")),176,175,174,173,172,178,185,186;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),176,175,174,173,172,177;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [214]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),167,166,165,164,163,170,171;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),167,166,165,164,163,170,169,214;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),167,166,165,164,163,162,161,160,168;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,151,154,158,157,156,159;
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0))
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [215]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [216];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [217];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [218];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_gt:real->real->bool)
                     ((real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)))
                     ((real_of_num:num->real)0))
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                ((real_of_num:num->real)0) [219]
            proof
              assume (set:real->bool) (x:real) [220];
              assume (set:real->bool) (x:real)
                     ==> (real_gt:real->real->bool)
                         ((real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)))
                         ((real_of_num:num->real)0) [221];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [222];
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [223];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [224];
              assume (ODD:num->bool) (n:num) [225];
              assume ~((a:real) = (real_of_num:num->real)0) [226];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [227];
              (real_gt:real->real->bool)
              ((real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)))
              ((real_of_num:num->real)0)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                  ((real_of_num:num->real)0) [228]
              proof
                assume (real_gt:real->real->bool)
                       ((real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)))
                       ((real_of_num:num->real)0) [229];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [230];
                (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_gt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [231]
                proof
                  assume (real_gt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [232];
                  assume (real_gt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [233];
                  assume (ODD:num->bool) (n:num) [234];
                  assume ~((a:real) = (real_of_num:num->real)0) [235];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [236];
                  (real_gt:real->real->bool)
                  ((real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) [237]
                  proof
                    assume (real_gt:real->real->bool)
                           ((real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)))
                           ((real_of_num:num->real)0) [238];
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool) (a:real)
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((d:real->real) (x:real)) [239]
                    proof
                      assume (real_lt:real->real->bool)
                             ((d:real->real) (x:real))
                             ((real_of_num:num->real)0) [240];
                      assume (real_lt:real->real->bool) (a:real)
                             ((real_of_num:num->real)0) [241];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_gt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real) (a:real)
                           (n:num))
                          ((p:real->real) (x:real)))
                          ((real_of_num:num->real)0) [242]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),236,235,234,233,232,241,240;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0) [243]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),236,235,234,233,232,241,240,242;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real)) [244]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((p:real->real) (x:real)) [245];
                        assume (real_lt:real->real->bool)
                               ((real_pow:real->num->real) (a:real)
                               (n:num))
                               ((real_of_num:num->real)0) [246];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_gt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((p:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real)) [247]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),236,235,234,233,232,241,240,246,245;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),236,235,234,233,232,241,240,246,245,247;
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_pow:real->num->real) (a:real) (n:num))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real)) [248]
                      proof
                        assume (real_lt:real->real->bool)
                               ((p:real->real) (x:real))
                               ((real_of_num:num->real)0) [249];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_pow:real->num->real) (a:real)
                               (n:num)) [250];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_gt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((d:real->real) (x:real)) [251]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),236,235,234,233,232,241,240,250,249;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),236,235,234,233,232,241,240,250,249,251;
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real)) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num)) /\
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real)) [252]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),236,235,234,233,232,241,240,244,248;
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((d:real->real) (x:real)) [253]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),236,235,234,233,232,241,240,252;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x < &0")),236,235,234,233,232,241,240,243,253;
                    (real_lt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (a:real) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((d:real->real) (x:real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((d:real->real) (x:real)) [254]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REPEAT STRIP_TAC),236,235,234,233,232,239;
                    (real_gt:real->real->bool)
                    ((real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)))
                    ((real_of_num:num->real)0)
                    ==> (real_gt:real->real->bool)
                        ((d:real->real) (x:real))
                        ((real_of_num:num->real)0) [255]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; real_gt]),236,235,234,233,232,254;
                    (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0) [256]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),236,235,234,233,232,238,255;
                    (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0) [257]
                    proof
                      assume (real_gt:real->real->bool)
                             ((d:real->real) (x:real))
                             ((real_of_num:num->real)0) [258];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_gt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((d:real->real) (x:real))
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real) (a:real)
                           (n:num))
                          ((p:real->real) (x:real)))
                          ((real_of_num:num->real)0) [259]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),236,235,234,233,232,238,258;
                      (real_gt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0) [260]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),236,235,234,233,232,238,258,259;
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((p:real->real) (x:real)) [261]
                      proof
                        assume (real_lt:real->real->bool)
                               ((p:real->real) (x:real))
                               ((real_of_num:num->real)0) [262];
                        assume (real_lt:real->real->bool)
                               ((real_pow:real->num->real) (a:real)
                               (n:num))
                               ((real_of_num:num->real)0) [263];
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real) (a:real) (n:num))
                        ((p:real->real) (x:real)) =
                        (d:real->real) (x:real)
                        ==> ~((a:real) = (real_of_num:num->real)0)
                        ==> (ODD:num->bool) (n:num)
                        ==> (real_gt:real->real->bool) (a:real)
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((real_mul:real->real->real) (a:real)
                            ((d:real->real) (x:real)))
                            ((real_of_num:num->real)0)
                        ==> (real_gt:real->real->bool)
                            ((d:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_pow:real->num->real) (a:real)
                            (n:num))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((p:real->real) (x:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((p:real->real) (x:real)) [264]
                          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),236,235,234,233,232,238,258,263,262;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),236,235,234,233,232,238,258,263,262,264;
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((real_of_num:num->real)0) /\
                      (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0) \/
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_pow:real->num->real) (a:real) (n:num)) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((p:real->real) (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((p:real->real) (x:real)) [265]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),236,235,234,233,232,238,258,261;
                      (real_gt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)))
                      ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((p:real->real) (x:real))
                          ((real_of_num:num->real)0) [266]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt]),236,235,234,233,232,238,258,265;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x > &0")),236,235,234,233,232,238,258,260,266;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x > &0")),236,235,234,233,232,238,256,257;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),236,235,234,233,232,237;
                (real_gt:real->real->bool)
                ((real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0) [267]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),227,226,225,224,223,230,231;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),227,226,225,224,223,230,229,267;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),227,226,225,224,223,222,221,220,228;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,151,154,218,217,216,219;
          !(x:real).
              (set:real->bool) (x:real)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0)
              ==> (!(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0)
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [268]
          proof
            let x be real;
            assume (set:real->bool) (x:real) [269];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0 [270];
            assume !(x:real).
                       (set:real->bool) (x:real)
                       ==> (q:real->real) (x:real) =
                           (real_of_num:num->real)0 [271];
            (set:real->bool) (x:real)
            ==> ((set:real->bool) (x:real)
                 ==> (real_mul:real->real->real) (a:real)
                     ((d:real->real) (x:real)) =
                     (real_of_num:num->real)0)
            ==> ((set:real->bool) (x:real)
                 ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
            ==> (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
            ==> (real_gt:real->real->bool) (a:real)
                ((real_of_num:num->real)0)
            ==> (ODD:num->bool) (n:num)
            ==> ~((a:real) = (real_of_num:num->real)0)
            ==> (real_mul:real->real->real)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((p:real->real) (x:real)) =
                (real_add:real->real->real)
                ((real_mul:real->real->real) ((c:real->real) (x:real))
                ((q:real->real) (x:real)))
                ((d:real->real) (x:real))
            ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [272]
            proof
              assume (set:real->bool) (x:real) [273];
              assume (set:real->bool) (x:real)
                     ==> (real_mul:real->real->real) (a:real)
                         ((d:real->real) (x:real)) =
                         (real_of_num:num->real)0 [274];
              assume (set:real->bool) (x:real)
                     ==> (q:real->real) (x:real) =
                         (real_of_num:num->real)0 [275];
              assume (real_gt:real->real->bool)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((real_of_num:num->real)0) [276];
              assume (real_gt:real->real->bool) (a:real)
                     ((real_of_num:num->real)0) [277];
              assume (ODD:num->bool) (n:num) [278];
              assume ~((a:real) = (real_of_num:num->real)0) [279];
              assume (real_mul:real->real->real)
                     ((real_pow:real->num->real) (a:real) (n:num))
                     ((p:real->real) (x:real)) =
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((c:real->real) (x:real))
                     ((q:real->real) (x:real)))
                     ((d:real->real) (x:real)) [280];
              (real_mul:real->real->real) (a:real)
              ((d:real->real) (x:real)) =
              (real_of_num:num->real)0
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0
              ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [281]
              proof
                assume (real_mul:real->real->real) (a:real)
                       ((d:real->real) (x:real)) =
                       (real_of_num:num->real)0 [282];
                assume (q:real->real) (x:real) =
                       (real_of_num:num->real)0 [283];
                (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)
                ==> (real_gt:real->real->bool) (a:real)
                    ((real_of_num:num->real)0)
                ==> (ODD:num->bool) (n:num)
                ==> ~((a:real) = (real_of_num:num->real)0)
                ==> (real_mul:real->real->real)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((p:real->real) (x:real)) =
                    (d:real->real) (x:real)
                ==> (real_mul:real->real->real) (a:real)
                    ((d:real->real) (x:real)) =
                    (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [284]
                proof
                  assume (real_gt:real->real->bool)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((real_of_num:num->real)0) [285];
                  assume (real_gt:real->real->bool) (a:real)
                         ((real_of_num:num->real)0) [286];
                  assume (ODD:num->bool) (n:num) [287];
                  assume ~((a:real) = (real_of_num:num->real)0) [288];
                  assume (real_mul:real->real->real)
                         ((real_pow:real->num->real) (a:real) (n:num))
                         ((p:real->real) (x:real)) =
                         (d:real->real) (x:real) [289];
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)) =
                  (real_of_num:num->real)0
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0 [290]
                  proof
                    assume (real_mul:real->real->real) (a:real)
                           ((d:real->real) (x:real)) =
                           (real_of_num:num->real)0 [291];
                    (d:real->real) (x:real) = (real_of_num:num->real)0 [292]
                      by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),289,288,287,286,285,291;
                    (d:real->real) (x:real) = (real_of_num:num->real)0
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0 [293]
                    proof
                      assume (d:real->real) (x:real) =
                             (real_of_num:num->real)0 [294];
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (d:real->real) (x:real)
                      ==> ~((a:real) = (real_of_num:num->real)0)
                      ==> (ODD:num->bool) (n:num)
                      ==> (real_gt:real->real->bool) (a:real)
                          ((real_of_num:num->real)0)
                      ==> (real_gt:real->real->bool)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((real_of_num:num->real)0)
                      ==> (real_mul:real->real->real) (a:real)
                          ((d:real->real) (x:real)) =
                          (real_of_num:num->real)0
                      ==> (d:real->real) (x:real) =
                          (real_of_num:num->real)0
                      ==> (real_mul:real->real->real)
                          ((real_pow:real->num->real) (a:real) (n:num))
                          ((p:real->real) (x:real)) =
                          (real_of_num:num->real)0 [295]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),289,288,287,286,285,291,294;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (real_of_num:num->real)0 [296]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),289,288,287,286,285,291,294,295;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (a:real) (n:num))
                      ((p:real->real) (x:real)) =
                      (real_of_num:num->real)0
                      ==> (p:real->real) (x:real) =
                          (real_of_num:num->real)0 [297]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),289,288,287,286,285,291,294;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "a pow n * p x = &0")),289,288,287,286,285,291,294,296,297;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "d x = &0")),289,288,287,286,285,291,292,293;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),289,288,287,286,285,290;
                (real_mul:real->real->real) (a:real)
                ((d:real->real) (x:real)) =
                (real_of_num:num->real)0
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [298]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x; REAL_MUL_RZERO; REAL_ADD_LID])),280,279,278,277,276,283,284;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),280,279,278,277,276,283,282,298;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> REWRITE_ASSUMS [x])),280,279,278,277,276,275,274,273,281;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (fun y -> try ISPEC (parse_term "x:real") y with | _ -> y)),5,9,8,151,154,271,270,269,272;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 3 (REPEAT STRIP_TAC),5,9,8,151,154,155,215,268;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 2 (CLAIM (parse_term "a pow n > &0")),5,9,8,151,152,153;
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
      (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set:real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set:real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [299]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (STRIP_TAC),5,9,8,10,150;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,9,8,299;
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (a:real) = (real_of_num:num->real)0
    ==> ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_lt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)))
                      ((real_of_num:num->real)0))
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_gt:real->real->bool)
                      ((p:real->real) (x:real))
                      ((real_of_num:num->real)0))) /\
        ((!(x:real).
              (set:real->bool) (x:real)
              ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (real_mul:real->real->real) (a:real)
                      ((d:real->real) (x:real)) =
                      (real_of_num:num->real)0)
         ==> (!(x:real).
                  (set:real->bool) (x:real)
                  ==> (p:real->real) (x:real) =
                      (real_of_num:num->real)0)) [300]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_ASSUMS [NEQ]),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "a < &0 \\/ a > &0 \\/ (a = &0)")),5,4,3,6,300;
  !(set':real->bool) (p:real->real) (q:real->real) 
      (c:real->real) (d:real->real) (a:real) 
      (n:num).
      (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (a:real) (n:num))
           ((p:real->real) (x:real)) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((c:real->real) (x:real))
           ((q:real->real) (x:real)))
           ((d:real->real) (x:real)))
      ==> (a:real) <> (real_of_num:num->real)0
      ==> (ODD:num->bool) (n:num)
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((p:real->real) (x:real))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (q:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (p:real->real) (x:real) =
                        (real_of_num:num->real)0)) [301]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT_N 10 STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; POLY_CMUL]),301;
|miz}))]);;
(* }}} *)

let NEQ_MULT_LT_LEM = prove_by_refinement(
  `!a q d d' set.
     a < &0 ==>
       ((interpsign set d Neg)  ==>
        (interpsign set (\x. a * d x) Pos)) /\
       ((interpsign set d Pos)  ==>
         (interpsign set (\x. a * d x) Neg)) /\
       ((interpsign set d Zero)  ==>
         (interpsign set (\x. a * d x) Zero))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:322:4:NEQ_MULT_LT_LEM:0", {miz|!(a:real) (q:?193320) (d:real->real) (d':?193328) (set':real->bool).
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (d:real->real)
         (Neg:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Pos:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (d:real->real)
         (Pos:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Neg:sign)) /\
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (set':real->bool)
         (d:real->real)
         (Zero:sign)
         ==> (interpsign:(real->bool)->(real->real)->sign->bool)
             (set':real->bool)
             (\(x:real).
                  (real_mul:real->real->real) (a:real)
                  ((d:real->real) (x:real)))
             (Zero:sign)) [1]
proof
  !(set':real->bool) (a:real) (x:real) (d:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_mul:real->real->real) (a:real)
          ((d:real->real) (x:real)))
          ((real_of_num:num->real)0) [2]
  proof
    let set be real->bool;
    let a x be real;
    let d be real->real;
    assume (set:real->bool) (x:real) [3];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [4];
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_MUL_GT; real_gt]),5,4,3;
  !(set':real->bool) (a:real) (x:real) (d:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (a:real)
          ((d:real->real) (x:real)))
          ((real_of_num:num->real)0) [6]
  proof
    let set be real->bool;
    let a x be real;
    let d be real->real;
    assume (set:real->bool) (x:real) [7];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((d:real->real) (x:real))
                   ((real_of_num:num->real)0) [8];
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_MUL_LT; real_gt]),9,8,7;
  !(set':real->bool) (a:real) (x:real) (d:real->real).
      (set':real->bool) (x:real)
      ==> (!(x:real).
               (set':real->bool) (x:real)
               ==> (d:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> (real_mul:real->real->real) (a:real)
          ((d:real->real) (x:real)) =
          (real_of_num:num->real)0 [10]
  proof
    let set be real->bool;
    let a x be real;
    let d be real->real;
    assume (set:real->bool) (x:real) [11];
    assume !(x:real).
               (set:real->bool) (x:real)
               ==> (d:real->real) (x:real) = (real_of_num:num->real)0 [12];
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [13];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_NOT_EQ; real_gt]),13,12,11;
  !(a:real) (d:real->real) (set':real->bool).
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> ((!(x:real).
                (set':real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_gt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (real_gt:real->real->bool)
                    ((d:real->real) (x:real))
                    ((real_of_num:num->real)0))
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)))
                        ((real_of_num:num->real)0))) /\
          ((!(x:real).
                (set':real->bool) (x:real)
                ==> (d:real->real) (x:real) = (real_of_num:num->real)0)
           ==> (!(x:real).
                    (set':real->bool) (x:real)
                    ==> (real_mul:real->real->real) (a:real)
                        ((d:real->real) (x:real)) =
                        (real_of_num:num->real)0)) [14]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; POLY_NEG]),14;
|miz}))]);;
(* }}} *)

let NEQ_MULT_GT_LEM = prove_by_refinement(
  `!a q d d' set.
     a > &0 ==>
       ((interpsign set d Neg)  ==>
         (interpsign set (\x. a * d x) Neg)) /\
       ((interpsign set d Pos)  ==>
         (interpsign set (\x. a * d x) Pos)) /\
       ((interpsign set d Zero)  ==>
         (interpsign set (\x. a * d x) Zero))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:341:4:NEQ_MULT_GT_LEM:0", {miz|forall a (q:?193394) d (d':?193402) set'.
    a > &0
    ==> (interpsign set' d Neg ==> interpsign set' (\x. a * d x) Neg) /\
        (interpsign set' d Pos ==> interpsign set' (\x. a * d x) Pos) /\
        (interpsign set' d Zero ==> interpsign set' (\x. a * d x) Zero) by (REWRITE_TAC [interpsign; POLY_NEG] THEN MESON_TAC [REAL_MUL_LT; REAL_ENTIRE; REAL_NOT_EQ; REAL_MUL_GT; real_gt]);
|miz}))]);;
(* }}} *)

let unknown_thm = Miz3_inline.prove(
  `!set p. (interpsign set p Unknown)`,
    ("@binding:Rqe/inferpsign_thms.ml:357:4:unknown_thm:0", {miz|forall set' p. interpsign set' p Unknown by MESON_TAC [interpsign];
|miz}));;

let ips_gt_nz_thm = prove_by_refinement(
  `!x. x > &0 ==> x <> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:361:4:ips_gt_nz_thm:0", {miz|forall x. x > &0 ==> x <> &0 by (REWRITE_TAC [NEQ] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let ips_lt_nz_thm = prove_by_refinement(
  `!x. x < &0 ==> x <> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferpsign_thms.ml:370:4:ips_lt_nz_thm:0", {miz|forall x. x < &0 ==> x <> &0 by (REWRITE_TAC [NEQ] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)
