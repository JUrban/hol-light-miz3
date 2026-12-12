(* ========================================================================= *)
(* Naive quantifier elimination for complex numbers.                         *)
(* ========================================================================= *)

needs "Complex/fundamental.ml";;

let NULLSTELLENSATZ_LEMMA = Miz3_inline.prove
 (`!n p q. (!x. (poly p x = Cx(&0)) ==> (poly q x = Cx(&0))) /\
           (degree p = n) /\ ~(n = 0)
           ==> p divides (q exp n)`,
  ("@binding:Complex/quelim.ml:7:4:NULLSTELLENSATZ_LEMMA:0", {miz|!(n:num) (p:(complex)list) 
    (q:(complex)list).
    (!(x:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)
         ==> (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
    ~((n:num) = 0)
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
        (n:num)) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(p:(complex)list) 
                    (q:(complex)list).
                    (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> 
                       (poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) /\
                    (degree:(complex)list->num) (p:(complex)list) =
                    (m:num) /\
                    ~((m:num) = 0)
                    ==> 
                    (poly_divides:(complex)list->(complex)list->bool)
                    (p:(complex)list)
                    ((poly_exp:(complex)list->num->(complex)list)
                     (q:(complex)list)
                    (m:num))))
      ==> (!(p:(complex)list) 
               (q:(complex)list).
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    (p:(complex)list)
                    (x:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)
                    ==> 
                    (poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (x:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) /\
               (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
               ~((n:num) = 0)
               ==> (poly_divides:(complex)list->(complex)list->bool)
                   (p:(complex)list)
                   ((poly_exp:(complex)list->num->(complex)list)
                    (q:(complex)list)
                   (n:num))) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(p:(complex)list) 
                  (q:(complex)list).
                  (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> 
                       (poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) /\
                  (degree:(complex)list->num) (p:(complex)list) =
                  (m:num) /\
                  ~((m:num) = 0)
                  ==> (poly_divides:(complex)list->(complex)list->bool)
                      (p:(complex)list)
                      ((poly_exp:(complex)list->num->(complex)list)
                       (q:(complex)list)
                      (m:num))))
    ==> (!(p:(complex)list) 
             (q:(complex)list).
             (!(x:complex).
                  (poly:(complex)list->complex->complex)
                  (p:(complex)list)
                  (x:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)
                  ==> (poly:(complex)list->complex->complex)
                      (q:(complex)list)
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
             ~((n:num) = 0)
             ==> (poly_divides:(complex)list->(complex)list->bool)
                 (p:(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  (q:(complex)list)
                 (n:num))) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(p:(complex)list) 
                          (q:(complex)list).
                          (!(x:complex).
                               (poly:(complex)list->complex->complex)
                               (p:(complex)list)
                               (x:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0)
                               ==> 
                               (poly:(complex)list->complex->complex)
                               (q:(complex)list)
                               (x:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0)) /\
                          (degree:(complex)list->num) (p:(complex)list) =
                          (m:num) /\
                          ~((m:num) = 0)
                          ==> (poly_divides:(complex)list->(complex)list->bool)
                              (p:(complex)list)
                              ((poly_exp:(complex)list->num->(complex)list)
                               (q:(complex)list)
                              (m:num))) [4];
      !(p:(complex)list) (q:(complex)list).
          (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
          ~((n:num) = 0)
          ==> (poly_divides:(complex)list->(complex)list->bool)
              (p:(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              (n:num)) [5]
      proof
        let p q be (complex)list;
        (?(a:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
            (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
            ~((n:num) = 0)
        ==> (poly_divides:(complex)list->(complex)list->bool)
            (p:(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             (q:(complex)list)
            (n:num)) [6]
        proof
          assume ?(a:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0) [7];
          !(a:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)
              ==> (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (poly:(complex)list->complex->complex)
                           (q:(complex)list)
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) /\
                  (degree:(complex)list->num) (p:(complex)list) =
                  (n:num) /\
                  ~((n:num) = 0)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [8]
          proof
            let a be complex;
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (!(x:complex).
                     (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) /\
                (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
                ~((n:num) = 0)
            ==> (poly_divides:(complex)list->(complex)list->bool)
                (p:(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 (q:(complex)list)
                (n:num)) [9]
            proof
              assume (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0) [10];
              (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) []
              ==> (poly:(complex)list->complex->complex)
                  (p:(complex)list) =
                  (poly:(complex)list->complex->complex) [] \/
                  ~((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list) =
                    0)
              ==> (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (poly:(complex)list->complex->complex)
                           (q:(complex)list)
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) /\
                  (degree:(complex)list->num) (p:(complex)list) =
                  (n:num) /\
                  ~((n:num) = 0)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [11]
              proof
                assume (poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) [] [12];
                (!(x:complex).
                     (poly:(complex)list->complex->complex) []
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) /\
                0 = (n:num) /\
                ~((n:num) = 0)
                ==> (poly_divides:(complex)list->(complex)list->bool)
                    (p:(complex)list)
                    ((poly_exp:(complex)list->num->(complex)list)
                     (q:(complex)list)
                    (n:num)) [13]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),4,10,12;
                (!(x:complex).
                     (poly:(complex)list->complex->complex) []
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)
                     ==> (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) /\
                (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
                ~((n:num) = 0)
                ==> (poly_divides:(complex)list->(complex)list->bool)
                    (p:(complex)list)
                    ((poly_exp:(complex)list->num->(complex)list)
                     (q:(complex)list)
                    (n:num)) [14]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DEGREE_ZERO]),4,10,12,13;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,12,14;
              ~((poly:(complex)list->complex->complex)
                (p:(complex)list) =
                (poly:(complex)list->complex->complex) [])
              ==> (poly:(complex)list->complex->complex)
                  (p:(complex)list) =
                  (poly:(complex)list->complex->complex) [] \/
                  ~((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list) =
                    0)
              ==> (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (poly:(complex)list->complex->complex)
                           (q:(complex)list)
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) /\
                  (degree:(complex)list->num) (p:(complex)list) =
                  (n:num) /\
                  ~((n:num) = 0)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [15]
              proof
                assume ~((poly:(complex)list->complex->complex)
                         (p:(complex)list) =
                         (poly:(complex)list->complex->complex) []) [16];
                ~((order:complex->(complex)list->num) (a:complex)
                  (p:(complex)list) =
                  0)
                ==> (!(x:complex).
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (x:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (poly:(complex)list->complex->complex)
                             (q:(complex)list)
                             (x:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)) /\
                    (degree:(complex)list->num) (p:(complex)list) =
                    (n:num) /\
                    ~((n:num) = 0)
                ==> (poly_divides:(complex)list->(complex)list->bool)
                    (p:(complex)list)
                    ((poly_exp:(complex)list->num->(complex)list)
                     (q:(complex)list)
                    (n:num)) [17]
                proof
                  assume ~((order:complex->(complex)list->num)
                           (a:complex)
                           (p:(complex)list) =
                           0) [18];
                  ~((n:num) = 0)
                  ==> (degree:(complex)list->num) (p:(complex)list) =
                      (n:num)
                  ==> (!(x:complex).
                           (poly:(complex)list->complex->complex)
                           (p:(complex)list)
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)
                           ==> (poly:(complex)list->complex->complex)
                               (q:(complex)list)
                               (x:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0))
                  ==> (poly_divides:(complex)list->(complex)list->bool)
                      (p:(complex)list)
                      ((poly_exp:(complex)list->num->(complex)list)
                       (q:(complex)list)
                      (n:num)) [19]
                  proof
                    assume ~((n:num) = 0) [20];
                    assume (degree:(complex)list->num)
                           (p:(complex)list) =
                           (n:num) [21];
                    assume !(x:complex).
                               (poly:(complex)list->complex->complex)
                               (p:(complex)list)
                               (x:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0)
                               ==> (poly:(complex)list->complex->complex)
                                   (q:(complex)list)
                                   (x:complex) =
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)0) [22];
                    ~(poly_divides:(complex)list->(complex)list->bool)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((SUC:num->num)
                     ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list))))
                     (p:(complex)list)
                    ==> (poly_divides:(complex)list->(complex)list->bool)
                        ((poly_exp:(complex)list->num->(complex)list)
                         [(complex_neg:complex->complex) (a:complex);
                          (Cx:real->complex) ((real_of_num:num->real)1)]
                        ((order:complex->(complex)list->num)
                         (a:complex)
                        (p:(complex)list)))
                        (p:(complex)list)
                    ==> (poly_divides:(complex)list->(complex)list->bool)
                        (p:(complex)list)
                        ((poly_exp:(complex)list->num->(complex)list)
                         (q:(complex)list)
                        (n:num)) [23]
                    proof
                      assume ~(poly_divides:(complex)list->(complex)list->bool)
                              ((poly_exp:(complex)list->num->(complex)list)
                               [(complex_neg:complex->complex)
                                (a:complex);
                                (Cx:real->complex)
                                ((real_of_num:num->real)1)]
                              ((SUC:num->num)
                              ((order:complex->(complex)list->num)
                               (a:complex)
                              (p:(complex)list))))
                              (p:(complex)list) [24];
                      assume (poly_divides:(complex)list->(complex)list->bool)
                             ((poly_exp:(complex)list->num->(complex)list)
                              [(complex_neg:complex->complex)
                               (a:complex);
                               (Cx:real->complex)
                               ((real_of_num:num->real)1)]
                             ((order:complex->(complex)list->num)
                              (a:complex)
                             (p:(complex)list)))
                             (p:(complex)list) [25];
                      (order:complex->(complex)list->num) (a:complex)
                      (p:(complex)list) <=
                      (n:num)
                      ==> (poly_divides:(complex)list->(complex)list->bool)
                          (p:(complex)list)
                          ((poly_exp:(complex)list->num->(complex)list)
                           (q:(complex)list)
                          (n:num)) [26]
                      proof
                        assume (order:complex->(complex)list->num)
                               (a:complex)
                               (p:(complex)list) <=
                               (n:num) [27];
                        (q:(complex)list) = []
                        ==> (q:(complex)list) = [] \/
                            (?(q':(complex)list).
                                 (q:(complex)list) =
                                 (poly_mul:(complex)list->(complex)list->(complex)list)
                                 [(complex_neg:complex->complex)
                                  (a:complex);
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)1)]
                                 (q':(complex)list))
                        ==> (poly_divides:(complex)list->(complex)list->bool)
                            (p:(complex)list)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) [28]
                        proof
                          assume (q:(complex)list) = [] [29];
                          (q:(complex)list) = [] \/
                          (?(q':(complex)list).
                               (q:(complex)list) =
                               (poly_mul:(complex)list->(complex)list->(complex)list)
                               [(complex_neg:complex->complex)
                                (a:complex);
                                (Cx:real->complex)
                                ((real_of_num:num->real)1)]
                               (q':(complex)list))
                          ==> (poly_divides:(complex)list->(complex)list->bool)
                              (p:(complex)list)
                              ((poly_exp:(complex)list->num->(complex)list)
                               (q:(complex)list)
                              (n:num)) [30]
                          proof
                            assume (q:(complex)list) = [] \/
                                   (?(q':(complex)list).
                                        (q:(complex)list) =
                                        (poly_mul:(complex)list->(complex)list->(complex)list)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                        (q':(complex)list)) [31];
                            ~(0 = 0)
                            ==> (poly:(complex)list->complex->complex)
                                ((poly_exp:(complex)list->num->(complex)list)
                                 (q:(complex)list)
                                0) =
                                (poly:(complex)list->complex->complex)
                                [] [32]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [poly_exp]),4,10,16,18,22,21,25,24,27,29,31;
                            !(n':num).
                                (~((n':num) = 0)
                                 ==> (poly:(complex)list->complex->complex)
                                     ((poly_exp:(complex)list->num->(complex)list)
                                      (q:(complex)list)
                                     (n':num)) =
                                     (poly:(complex)list->complex->complex)
                                     [])
                                ==> ~((SUC:num->num) (n':num) = 0)
                                ==> (poly:(complex)list->complex->complex)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     (q:(complex)list)
                                    ((SUC:num->num) (n':num))) =
                                    (poly:(complex)list->complex->complex)
                                    [] [33]
                            proof
                              let n' be num;
                              assume ~((n':num) = 0)
                                     ==> (poly:(complex)list->complex->complex)
                                         ((poly_exp:(complex)list->num->(complex)list)
                                          (q:(complex)list)
                                         (n':num)) =
                                         (poly:(complex)list->complex->complex)
                                         [] [34];
                              ~((SUC:num->num) (n':num) = 0)
                              ==> (poly:(complex)list->complex->complex)
                                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                                   []
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   []
                                  (n':num))) =
                                  (poly:(complex)list->complex->complex)
                                  [] [35]
                              proof
                                assume ~((SUC:num->num) (n':num) = 0) [36];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; COMPLEX_MUL_LZERO; poly]),4,10,16,18,22,21,25,24,27,29,31,34,36;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly_exp]),4,10,16,18,22,21,25,24,27,29,31,34,35;
                            !(n:num).
                                ~((n:num) = 0)
                                ==> (poly:(complex)list->complex->complex)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     (q:(complex)list)
                                    (n:num)) =
                                    (poly:(complex)list->complex->complex)
                                    [] [37]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,10,16,18,22,21,25,24,27,29,31,32,33;
                            ~((n:num) = 0)
                            ==> (poly:(complex)list->complex->complex)
                                ((poly_exp:(complex)list->num->(complex)list)
                                 (q:(complex)list)
                                (n:num)) =
                                (poly:(complex)list->complex->complex)
                                [] [38]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,10,16,18,22,21,25,24,27,29,31,37;
                            (poly:(complex)list->complex->complex)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) =
                            (poly:(complex)list->complex->complex) [] [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),4,10,16,18,22,21,20,25,24,27,29,31,38;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLY_DIVIDES_ZERO),4,10,16,18,22,21,20,25,24,27,29,31,39;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,10,16,18,22,21,20,25,24,27,29,30;
                        ~((q:(complex)list) = [])
                        ==> (q:(complex)list) = [] \/
                            (?(q':(complex)list).
                                 (q:(complex)list) =
                                 (poly_mul:(complex)list->(complex)list->(complex)list)
                                 [(complex_neg:complex->complex)
                                  (a:complex);
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)1)]
                                 (q':(complex)list))
                        ==> (poly_divides:(complex)list->(complex)list->bool)
                            (p:(complex)list)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) [40]
                        proof
                          assume ~((q:(complex)list) = []) [41];
                          !(r:(complex)list).
                              ~((poly_mul:(complex)list->(complex)list->(complex)list)
                                [(complex_neg:complex->complex)
                                 (a:complex);
                                 (Cx:real->complex)
                                 ((real_of_num:num->real)1)]
                                (r:(complex)list) =
                                [])
                              ==> (order:complex->(complex)list->num)
                                  (a:complex)
                                  (p:(complex)list) <=
                                  (n:num)
                              ==> ~(poly_divides:(complex)list->(complex)list->bool)
                                   ((poly_exp:(complex)list->num->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   ((SUC:num->num)
                                   ((order:complex->(complex)list->num)
                                    (a:complex)
                                   (p:(complex)list))))
                                   (p:(complex)list)
                              ==> (poly_divides:(complex)list->(complex)list->bool)
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   [(complex_neg:complex->complex)
                                    (a:complex);
                                    (Cx:real->complex)
                                    ((real_of_num:num->real)1)]
                                  ((order:complex->(complex)list->num)
                                   (a:complex)
                                  (p:(complex)list)))
                                  (p:(complex)list)
                              ==> ~((n:num) = 0)
                              ==> (degree:(complex)list->num)
                                  (p:(complex)list) =
                                  (n:num)
                              ==> (!(x:complex).
                                       (poly:(complex)list->complex->complex)
                                       (p:(complex)list)
                                       (x:complex) =
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)0)
                                       ==> (poly:(complex)list->complex->complex)
                                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                                            [(complex_neg:complex->complex)
                                             (a:complex);
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)1)]
                                           (r:(complex)list))
                                           (x:complex) =
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)0))
                              ==> (poly_divides:(complex)list->(complex)list->bool)
                                  (p:(complex)list)
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   (r:(complex)list))
                                  (n:num)) [42]
                          proof
                            let r be (complex)list;
                            assume ~((poly_mul:(complex)list->(complex)list->(complex)list)
                                     [(complex_neg:complex->complex)
                                      (a:complex);
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)1)]
                                     (r:(complex)list) =
                                     []) [43];
                            assume (order:complex->(complex)list->num)
                                   (a:complex)
                                   (p:(complex)list) <=
                                   (n:num) [44];
                            assume ~(poly_divides:(complex)list->(complex)list->bool)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     [(complex_neg:complex->complex)
                                      (a:complex);
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)1)]
                                    ((SUC:num->num)
                                    ((order:complex->(complex)list->num)
                                     (a:complex)
                                    (p:(complex)list))))
                                    (p:(complex)list) [45];
                            assume (poly_divides:(complex)list->(complex)list->bool)
                                   ((poly_exp:(complex)list->num->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   ((order:complex->(complex)list->num)
                                    (a:complex)
                                   (p:(complex)list)))
                                   (p:(complex)list) [46];
                            assume ~((n:num) = 0) [47];
                            assume (degree:(complex)list->num)
                                   (p:(complex)list) =
                                   (n:num) [48];
                            assume !(x:complex).
                                       (poly:(complex)list->complex->complex)
                                       (p:(complex)list)
                                       (x:complex) =
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)0)
                                       ==> (poly:(complex)list->complex->complex)
                                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                                            [(complex_neg:complex->complex)
                                             (a:complex);
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)1)]
                                           (r:(complex)list))
                                           (x:complex) =
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)0) [49];
                            !(s:(complex)list).
                                (poly:(complex)list->complex->complex)
                                (p:(complex)list) =
                                (poly:(complex)list->complex->complex)
                                ((poly_mul:(complex)list->(complex)list->(complex)list)
                                 ((poly_exp:(complex)list->num->(complex)list)
                                  [(complex_neg:complex->complex)
                                   (a:complex);
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)1)]
                                 ((order:complex->(complex)list->num)
                                  (a:complex)
                                 (p:(complex)list)))
                                (s:(complex)list))
                                ==> (poly_divides:(complex)list->(complex)list->bool)
                                    (p:(complex)list)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     (r:(complex)list))
                                    (n:num)) [50]
                            proof
                              let s be (complex)list;
                              assume (poly:(complex)list->complex->complex)
                                     (p:(complex)list) =
                                     (poly:(complex)list->complex->complex)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      ((poly_exp:(complex)list->num->(complex)list)
                                       [(complex_neg:complex->complex)
                                        (a:complex);
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)1)]
                                      ((order:complex->(complex)list->num)
                                       (a:complex)
                                      (p:(complex)list)))
                                     (s:(complex)list)) [51];
                              (poly:(complex)list->complex->complex)
                              (s:(complex)list) =
                              (poly:(complex)list->complex->complex) []
                              ==> (F:bool) [52]
                              proof
                                assume (poly:(complex)list->complex->complex)
                                       (s:(complex)list) =
                                       (poly:(complex)list->complex->complex)
                                       [] [53];
                                ~((poly:(complex)list->complex->complex)
                                  (p:(complex)list) =
                                  (poly:(complex)list->complex->complex)
                                  [])
                                ==> (F:bool) [54]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [POLY_ENTIRE]),4,10,18,49,48,47,45,44,43,51,53;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(poly p = poly [])")),4,10,16,18,49,48,47,45,44,43,51,53,54;
                              ~((poly:(complex)list->complex->complex)
                                (s:(complex)list) =
                                (poly:(complex)list->complex->complex)
                                []) [55]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,10,16,18,49,48,47,45,44,43,51,52;
                              ~((poly:(complex)list->complex->complex)
                                (s:(complex)list) =
                                (poly:(complex)list->complex->complex)
                                [])
                              ==> (poly_divides:(complex)list->(complex)list->bool)
                                  (p:(complex)list)
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   (r:(complex)list))
                                  (n:num)) [56]
                              proof
                                assume ~((poly:(complex)list->complex->complex)
                                         (s:(complex)list) =
                                         (poly:(complex)list->complex->complex)
                                         []) [57];
                                (degree:(complex)list->num)
                                (s:(complex)list) =
                                0
                                ==> (poly_divides:(complex)list->(complex)list->bool)
                                    (p:(complex)list)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     (r:(complex)list))
                                    (n:num)) [58]
                                proof
                                  assume (degree:(complex)list->num)
                                         (s:(complex)list) =
                                         0 [59];
                                  ((((==>) :bool->bool->bool)
                                    (((~) :bool->bool)
                                     ((((=) :(complex)list->(complex)list->bool)
                                       (NIL :(complex)list))
                                      (NIL :(complex)list))))
                                   ((((==>) :bool->bool->bool)
                                     ((((=) :num->num->bool)
                                       ((PRE :num->num)
                                        ((LENGTH :(complex)list->num)
                                         (NIL :(complex)list))))
                                      ((NUMERAL :num->num) (_0 :num))))
                                    ((((=) :(complex->complex)->(complex->complex)->bool)
                                      ((poly :(complex)list->complex->complex)
                                       (NIL :(complex)list)))
                                     ((poly :(complex)list->complex->complex)
                                      (((CONS :complex->(complex)list->(complex)list)
                                        ((LAST :(complex)list->complex)
                                         (NIL :(complex)list)))
                                       (NIL :(complex)list)))))) [60]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [NOT_CONS_NIL]),4,10,16,18,49,48,47,45,44,43,51,57;
                                  !(h:complex) (t:(complex)list).
                                      (~((t:(complex)list) = [])
                                       ==> (PRE:num->num)
                                           ((LENGTH:(complex)list->num)
                                           (t:(complex)list)) =
                                           0
                                       ==> (poly:(complex)list->complex->complex)
                                           (t:(complex)list) =
                                           (poly:(complex)list->complex->complex)
                                           [(LAST:(complex)list->complex)
                                            (t:(complex)list)])
                                      ==> ~((CONS:complex->(complex)list->(complex)list)
                                            (h:complex)
                                            (t:(complex)list) =
                                            [])
                                      ==> (PRE:num->num)
                                          ((LENGTH:(complex)list->num)
                                          ((CONS:complex->(complex)list->(complex)list)
                                           (h:complex)
                                          (t:(complex)list))) =
                                          0
                                      ==> (poly:(complex)list->complex->complex)
                                          ((CONS:complex->(complex)list->(complex)list)
                                           (h:complex)
                                          (t:(complex)list)) =
                                          (poly:(complex)list->complex->complex)
                                          [(LAST:(complex)list->complex)
                                           ((CONS:complex->(complex)list->(complex)list)
                                            (h:complex)
                                           (t:(complex)list))] [61]
                                  proof
                                    let h be complex;
                                    let t be (complex)list;
                                    assume ~((t:(complex)list) = [])
                                           ==> (PRE:num->num)
                                               ((LENGTH:(complex)list->num)
                                               (t:(complex)list)) =
                                               0
                                           ==> (poly:(complex)list->complex->complex)
                                               (t:(complex)list) =
                                               (poly:(complex)list->complex->complex)
                                               [(LAST:(complex)list->complex)
                                                (t:(complex)list)] [62];
                                    (t:(complex)list) = []
                                    ==> (LENGTH:(complex)list->num)
                                        (t:(complex)list) =
                                        0
                                    ==> (poly:(complex)list->complex->complex)
                                        ((CONS:complex->(complex)list->(complex)list)
                                         (h:complex)
                                        (t:(complex)list)) =
                                        (poly:(complex)list->complex->complex)
                                        [(h:complex)] [63]
                                    proof
                                      assume (t:(complex)list) = [] [64];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,10,16,18,49,48,47,45,44,43,51,57,62,64;
                                    ~((t:(complex)list) = [])
                                    ==> (LENGTH:(complex)list->num)
                                        (t:(complex)list) =
                                        0
                                    ==> (poly:(complex)list->complex->complex)
                                        ((CONS:complex->(complex)list->(complex)list)
                                         (h:complex)
                                        (t:(complex)list)) =
                                        (poly:(complex)list->complex->complex)
                                        [(LAST:(complex)list->complex)
                                         (t:(complex)list)] [65]
                                    proof
                                      assume ~((t:(complex)list) = []) [66];
                                      (LENGTH:(complex)list->num)
                                      (t:(complex)list) =
                                      0
                                      ==> (poly:(complex)list->complex->complex)
                                          ((CONS:complex->(complex)list->(complex)list)
                                           (h:complex)
                                          (t:(complex)list)) =
                                          (poly:(complex)list->complex->complex)
                                          [(LAST:(complex)list->complex)
                                           (t:(complex)list)] [67]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH_EQ_NIL]),4,10,16,18,49,48,47,45,44,43,51,57,62,66;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,18,49,48,47,45,44,43,51,57,62,66,67;
                                    (LENGTH:(complex)list->num)
                                    (t:(complex)list) =
                                    0
                                    ==> (poly:(complex)list->complex->complex)
                                        ((CONS:complex->(complex)list->(complex)list)
                                         (h:complex)
                                        (t:(complex)list)) =
                                        (poly:(complex)list->complex->complex)
                                        [if (t:(complex)list) = []
                                         then (h:complex)
                                         else (LAST:(complex)list->complex)
                                              (t:(complex)list)] [68]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,10,16,18,49,48,47,45,44,43,51,57,62,63,65;
                                    (PRE:num->num)
                                    ((LENGTH:(complex)list->num)
                                    ((CONS:complex->(complex)list->(complex)list)
                                     (h:complex)
                                    (t:(complex)list))) =
                                    0
                                    ==> (poly:(complex)list->complex->complex)
                                        ((CONS:complex->(complex)list->(complex)list)
                                         (h:complex)
                                        (t:(complex)list)) =
                                        (poly:(complex)list->complex->complex)
                                        [(LAST:(complex)list->complex)
                                         ((CONS:complex->(complex)list->(complex)list)
                                          (h:complex)
                                         (t:(complex)list))] [69]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; PRE; poly; LAST]),4,10,16,18,49,48,47,45,44,43,51,57,62,68;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL]),4,10,16,18,49,48,47,45,44,43,51,57,62,69;
                                  !(s:(complex)list).
                                      ~((s:(complex)list) = [])
                                      ==> (PRE:num->num)
                                          ((LENGTH:(complex)list->num)
                                          (s:(complex)list)) =
                                          0
                                      ==> (poly:(complex)list->complex->complex)
                                          (s:(complex)list) =
                                          (poly:(complex)list->complex->complex)
                                          [(LAST:(complex)list->complex)
                                           (s:(complex)list)] [70]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,10,16,18,49,48,47,45,44,43,51,57,60,61;
                                  ~((normalize:(complex)list->(complex)list)
                                    (s:(complex)list) =
                                    [])
                                  ==> (PRE:num->num)
                                      ((LENGTH:(complex)list->num)
                                      ((normalize:(complex)list->(complex)list)
                                      (s:(complex)list))) =
                                      0
                                  ==> (poly:(complex)list->complex->complex)
                                      ((normalize:(complex)list->(complex)list)
                                      (s:(complex)list)) =
                                      (poly:(complex)list->complex->complex)
                                      [(LAST:(complex)list->complex)
                                       ((normalize:(complex)list->(complex)list)
                                       (s:(complex)list))] [71]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "normalize s"), (parse_term "s:complex list"))),4,10,16,18,49,48,47,45,44,43,51,57,70;
                                  ~((normalize:(complex)list->(complex)list)
                                    (s:(complex)list) =
                                    [])
                                  ==> (degree:(complex)list->num)
                                      (s:(complex)list) =
                                      0
                                  ==> (poly:(complex)list->complex->complex)
                                      ((normalize:(complex)list->(complex)list)
                                      (s:(complex)list)) =
                                      (poly:(complex)list->complex->complex)
                                      [(LAST:(complex)list->complex)
                                       ((normalize:(complex)list->(complex)list)
                                       (s:(complex)list))] [72]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [degree]),4,10,16,18,49,48,47,45,44,43,51,57,71;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) =
                                  0
                                  ==> (poly:(complex)list->complex->complex)
                                      ((normalize:(complex)list->(complex)list)
                                      (s:(complex)list)) =
                                      (poly:(complex)list->complex->complex)
                                      [(LAST:(complex)list->complex)
                                       ((normalize:(complex)list->(complex)list)
                                       (s:(complex)list))] [73]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [POLY_NORMALIZE_ZERO]))),4,10,16,18,49,48,47,45,44,43,51,57,72;
                                  (poly:(complex)list->complex->complex)
                                  ((normalize:(complex)list->(complex)list)
                                  (s:(complex)list)) =
                                  (poly:(complex)list->complex->complex)
                                  [(LAST:(complex)list->complex)
                                   ((normalize:(complex)list->(complex)list)
                                   (s:(complex)list))] [74]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "degree s = 0")),4,10,16,18,49,48,47,45,44,43,51,57,59,73;
                                  (poly:(complex)list->complex->complex)
                                  (s:(complex)list) =
                                  (poly:(complex)list->complex->complex)
                                  [(LAST:(complex)list->complex)
                                   ((normalize:(complex)list->(complex)list)
                                   (s:(complex)list))] [75]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM POLY_NORMALIZE]),4,10,16,18,49,48,47,45,44,43,51,57,59,74;
                                  ~((LAST:(complex)list->complex)
                                    ((normalize:(complex)list->(complex)list)
                                    (s:(complex)list)) =
                                    (Cx:real->complex)
                                    ((real_of_num:num->real)0)) /\
                                  (poly:(complex)list->complex->complex)
                                  (s:(complex)list) =
                                  (poly:(complex)list->complex->complex)
                                  [(LAST:(complex)list->complex)
                                   ((normalize:(complex)list->(complex)list)
                                   (s:(complex)list))] [76]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NORMAL_NORMALIZE; GSYM POLY_NORMALIZE_ZERO]),4,10,16,18,49,48,47,45,44,43,51,57,59,75;
                                  ?(k:complex).
                                      ~((k:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0)) /\
                                      (poly:(complex)list->complex->complex)
                                      (s:(complex)list) =
                                      (poly:(complex)list->complex->complex)
                                      [(k:complex)] [77]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "LAST(normalize s)")),4,10,16,18,49,48,47,45,44,43,51,57,59,76;
                                  !(k:complex).
                                      (poly:(complex)list->complex->complex)
                                      (s:(complex)list) =
                                      (poly:(complex)list->complex->complex)
                                      [(k:complex)]
                                      ==> ~((k:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0))
                                      ==> (poly_divides:(complex)list->(complex)list->bool)
                                          (p:(complex)list)
                                          ((poly_exp:(complex)list->num->(complex)list)
                                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                                            [(complex_neg:complex->complex)
                                             (a:complex);
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)1)]
                                           (r:(complex)list))
                                          (n:num)) [78]
                                  proof
                                    let k be complex;
                                    assume (poly:(complex)list->complex->complex)
                                           (s:(complex)list) =
                                           (poly:(complex)list->complex->complex)
                                           [(k:complex)] [79];
                                    assume ~((k:complex) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0)) [80];
                                    !(z:complex).
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        (n:num))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        (n:num)) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          (z:complex))
                                         ((order:complex->(complex)list->num)
                                          (a:complex)
                                         (p:(complex)list)))
                                        ((poly:(complex)list->complex->complex)
                                         [(k:complex)]
                                        (z:complex)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_inv:complex->complex)
                                           (k:complex)]
                                         (z:complex))
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          (z:complex))
                                         ((n:num) -
                                          (order:complex->(complex)list->num)
                                          (a:complex)
                                          (p:(complex)list)))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        (n:num)))) [81]
                                    proof
                                      let z be complex;
                                      (complex_pow:complex->num->complex)
                                      ((complex_add:complex->complex->complex)
                                       ((complex_neg:complex->complex)
                                       (a:complex))
                                      (z:complex))
                                      (n:num) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_pow:complex->num->complex)
                                       ((complex_add:complex->complex->complex)
                                        ((complex_neg:complex->complex)
                                        (a:complex))
                                       (z:complex))
                                      (n:num))
                                      ((complex_mul:complex->complex->complex)
                                       ((complex_inv:complex->complex)
                                       (k:complex))
                                      (k:complex)) [82]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COMPLEX_MUL_LINV; COMPLEX_MUL_RID]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79;
                                      (complex_pow:complex->num->complex)
                                      ((poly:(complex)list->complex->complex)
                                       [(complex_neg:complex->complex)
                                        (a:complex);
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)1)]
                                      (z:complex))
                                      (n:num) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (z:complex))
                                      (n:num))
                                      ((complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_inv:complex->complex)
                                         (k:complex)]
                                       (z:complex))
                                      ((poly:(complex)list->complex->complex)
                                       [(k:complex)]
                                      (z:complex))) [83]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RID]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,82;
                                      (complex_pow:complex->num->complex)
                                      ((poly:(complex)list->complex->complex)
                                       [(complex_neg:complex->complex)
                                        (a:complex);
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)1)]
                                      (z:complex))
                                      (n:num) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (z:complex))
                                      ((n:num) -
                                       (order:complex->(complex)list->num)
                                       (a:complex)
                                       (p:(complex)list) +
                                       (order:complex->(complex)list->num)
                                       (a:complex)
                                       (p:(complex)list)))
                                      ((complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_inv:complex->complex)
                                         (k:complex)]
                                       (z:complex))
                                      ((poly:(complex)list->complex->complex)
                                       [(k:complex)]
                                      (z:complex))) [84]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,83;
                                      (complex_pow:complex->num->complex)
                                      ((poly:(complex)list->complex->complex)
                                       [(complex_neg:complex->complex)
                                        (a:complex);
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)1)]
                                      (z:complex))
                                      (n:num) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_mul:complex->complex->complex)
                                       ((complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         [(complex_neg:complex->complex)
                                          (a:complex);
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)1)]
                                        (z:complex))
                                       ((n:num) -
                                        (order:complex->(complex)list->num)
                                        (a:complex)
                                        (p:(complex)list)))
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (z:complex))
                                      ((order:complex->(complex)list->num)
                                       (a:complex)
                                      (p:(complex)list))))
                                      ((complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_inv:complex->complex)
                                         (k:complex)]
                                       (z:complex))
                                      ((poly:(complex)list->complex->complex)
                                       [(k:complex)]
                                      (z:complex))) [85]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_POW_ADD]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,84;
                                      (complex_mul:complex->complex->complex)
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (z:complex))
                                      (n:num)) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_mul:complex->complex->complex)
                                       ((complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        ((n:num) -
                                         (order:complex->(complex)list->num)
                                         (a:complex)
                                         (p:(complex)list)))
                                       ((complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         [(complex_neg:complex->complex)
                                          (a:complex);
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)1)]
                                        (z:complex))
                                       ((order:complex->(complex)list->num)
                                        (a:complex)
                                       (p:(complex)list))))
                                      ((complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_inv:complex->complex)
                                         (k:complex)]
                                       (z:complex))
                                      ((poly:(complex)list->complex->complex)
                                       [(k:complex)]
                                      (z:complex)))) [86]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,85;
                                      (complex_mul:complex->complex->complex)
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (z:complex))
                                      (n:num))
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        (r:(complex)list)
                                       (z:complex))
                                      (n:num)) =
                                      (complex_mul:complex->complex->complex)
                                      ((complex_mul:complex->complex->complex)
                                       ((complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        ((n:num) -
                                         (order:complex->(complex)list->num)
                                         (a:complex)
                                         (p:(complex)list)))
                                       ((complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         [(complex_neg:complex->complex)
                                          (a:complex);
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)1)]
                                        (z:complex))
                                       ((order:complex->(complex)list->num)
                                        (a:complex)
                                       (p:(complex)list))))
                                      ((complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        [(complex_inv:complex->complex)
                                         (k:complex)]
                                       (z:complex))
                                      ((poly:(complex)list->complex->complex)
                                       [(k:complex)]
                                      (z:complex))))
                                      ((complex_pow:complex->num->complex)
                                       ((poly:(complex)list->complex->complex)
                                        (r:(complex)list)
                                       (z:complex))
                                      (n:num)) [87]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,86;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (a:complex) (b:complex))\n((complex_mul:complex->complex->complex) (c:complex)\n((complex_mul:complex->complex->complex) (d:complex) (e:complex))) =\n(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex)\n ((complex_mul:complex->complex->complex) (d:complex) (a:complex))\n((complex_mul:complex->complex->complex) (c:complex) (b:complex)))\n(e:complex)")]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,87;
                                    !(x:complex).
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (x:complex))
                                        (n:num))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (x:complex))
                                        (n:num)) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          (x:complex))
                                         ((order:complex->(complex)list->num)
                                          (a:complex)
                                         (p:(complex)list)))
                                        ((poly:(complex)list->complex->complex)
                                         [(k:complex)]
                                        (x:complex)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_inv:complex->complex)
                                           (k:complex)]
                                         (x:complex))
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          (x:complex))
                                         ((n:num) -
                                          (order:complex->(complex)list->num)
                                          (a:complex)
                                          (p:(complex)list)))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (x:complex))
                                        (n:num)))) [88]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,81;
                                    (poly:(complex)list->complex->complex)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     (r:(complex)list))
                                    (n:num)) =
                                    (poly:(complex)list->complex->complex)
                                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                                     (p:(complex)list)
                                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                                     [(complex_inv:complex->complex)
                                      (k:complex)]
                                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                                     ((poly_exp:(complex)list->num->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     ((n:num) -
                                      (order:complex->(complex)list->num)
                                      (a:complex)
                                      (p:(complex)list)))
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     (r:(complex)list)
                                    (n:num))))) [89]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_EXP; COMPLEX_POW_MUL]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,88;
                                    ?(q:(complex)list).
                                        (poly:(complex)list->complex->complex)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) =
                                        (poly:(complex)list->complex->complex)
                                        ((poly_mul:(complex)list->(complex)list->(complex)list)
                                         (p:(complex)list)
                                        (q:(complex)list)) [90]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list)\n[(complex_inv:complex->complex) (k:complex)]\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((n:num) -\n  (order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_exp:(complex)list->num->(complex)list) (r:(complex)list) (n:num)))")),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,89;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,10,16,18,49,48,47,45,44,43,51,57,59,80,79,90;
                                  (?(k:complex).
                                       ~((k:complex) =
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)0)) /\
                                       (poly:(complex)list->complex->complex)
                                       (s:(complex)list) =
                                       (poly:(complex)list->complex->complex)
                                       [(k:complex)])
                                  ==> (poly_divides:(complex)list->(complex)list->bool)
                                      (p:(complex)list)
                                      ((poly_exp:(complex)list->num->(complex)list)
                                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (r:(complex)list))
                                      (n:num)) [91]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:complex") STRIP_ASSUME_TAC)),4,10,16,18,49,48,47,45,44,43,51,57,59,78;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. ~(k = Cx(&0)) /\\ (poly s = poly [k])") MP_TAC),4,10,16,18,49,48,47,45,44,43,51,57,59,77,91;
                                ~((degree:(complex)list->num)
                                  (s:(complex)list) =
                                  0)
                                ==> (poly_divides:(complex)list->(complex)list->bool)
                                    (p:(complex)list)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     (r:(complex)list))
                                    (n:num)) [92]
                                proof
                                  assume ~((degree:(complex)list->num)
                                           (s:(complex)list) =
                                           0) [93];
                                  ~((order:complex->(complex)list->num)
                                    (a:complex)
                                    (p:(complex)list) =
                                    0)
                                  ==> (degree:(complex)list->num)
                                      (s:(complex)list) <
                                      (degree:(complex)list->num)
                                      (s:(complex)list) +
                                      (order:complex->(complex)list->num)
                                      (a:complex)
                                      (p:(complex)list) [94]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,10,16,49,48,47,45,44,43,51,57,93;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (degree:(complex)list->num)
                                  (s:(complex)list) +
                                  (order:complex->(complex)list->num)
                                  (a:complex)
                                  (p:(complex)list) [95]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(order a p = 0)")),4,10,16,18,49,48,47,45,44,43,51,57,93,94;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (if (poly:(complex)list->complex->complex)
                                      (s:(complex)list) =
                                      (poly:(complex)list->complex->complex)
                                      []
                                   then 0
                                   else (degree:(complex)list->num)
                                        (s:(complex)list) +
                                        (order:complex->(complex)list->num)
                                        (a:complex)
                                        (p:(complex)list)) [96]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,18,49,48,47,45,44,43,51,57,93,95;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (degree:(complex)list->num)
                                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                                   ((poly_exp:(complex)list->num->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   ((order:complex->(complex)list->num)
                                    (a:complex)
                                   (p:(complex)list)))
                                  (s:(complex)list)) [97]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LINEAR_POW_MUL_DEGREE]),4,10,16,18,49,48,47,45,44,43,51,57,93,96;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (degree:(complex)list->num)
                                  (p:(complex)list) [98]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP DEGREE_WELLDEF))),4,10,16,18,49,48,47,45,44,43,51,57,93,97;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (n:num) [99]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),4,10,16,18,49,48,47,45,44,43,51,57,93,98;
                                  (degree:(complex)list->num)
                                  (s:(complex)list) <
                                  (n:num)
                                  ==> (poly_divides:(complex)list->(complex)list->bool)
                                      (p:(complex)list)
                                      ((poly_exp:(complex)list->num->(complex)list)
                                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (r:(complex)list))
                                      (n:num)) [100]
                                  proof
                                    assume (degree:(complex)list->num)
                                           (s:(complex)list) <
                                           (n:num) [101];
                                    !(z:complex).
                                        (poly:(complex)list->complex->complex)
                                        (s:(complex)list)
                                        (z:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0)
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [102]
                                    proof
                                      let z be complex;
                                      (poly:(complex)list->complex->complex)
                                      (s:(complex)list)
                                      (z:complex) =
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)0)
                                      ==> (poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                          (z:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0) [103]
                                      proof
                                        assume (poly:(complex)list->complex->complex)
                                               (s:(complex)list)
                                               (z:complex) =
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)0) [104];
                                        (poly:(complex)list->complex->complex)
                                        (s:(complex)list)
                                        (a:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0)
                                        ==> (F:bool) [105]
                                        proof
                                          assume (poly:(complex)list->complex->complex)
                                                 (s:(complex)list)
                                                 (a:complex) =
                                                 (Cx:real->complex)
                                                 ((real_of_num:num->real)0) [106];
                                          ~((s:(complex)list) = []) [107]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,16,18,48,47,45,44,43,51,57,93,101;
                                          !(u:(complex)list).
                                              (degree:(complex)list->num)
                                              ((poly_mul:(complex)list->(complex)list->(complex)list)
                                               [(complex_neg:complex->complex)
                                                (a:complex);
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)1)]
                                              (u:(complex)list)) <
                                              (n:num)
                                              ==> ~((degree:(complex)list->num)
                                                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                     [(complex_neg:complex->complex)
                                                      (a:complex);
                                                      (Cx:real->complex)
                                                      ((real_of_num:num->real)1)]
                                                    (u:(complex)list)) =
                                                    0)
                                              ==> ~((poly:(complex)list->complex->complex)
                                                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                     [(complex_neg:complex->complex)
                                                      (a:complex);
                                                      (Cx:real->complex)
                                                      ((real_of_num:num->real)1)]
                                                    (u:(complex)list)) =
                                                    (poly:(complex)list->complex->complex)
                                                    [])
                                              ==> (poly:(complex)list->complex->complex)
                                                  (p:(complex)list) =
                                                  (poly:(complex)list->complex->complex)
                                                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                   ((poly_exp:(complex)list->num->(complex)list)
                                                    [(complex_neg:complex->complex)
                                                     (a:complex);
                                                     (Cx:real->complex)
                                                     ((real_of_num:num->real)1)]
                                                   ((order:complex->(complex)list->num)
                                                    (a:complex)
                                                   (p:(complex)list)))
                                                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                   [(complex_neg:complex->complex)
                                                    (a:complex);
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)1)]
                                                  (u:(complex)list)))
                                              ==> (F:bool) [108]
                                          proof
                                            let u be (complex)list;
                                            assume (degree:(complex)list->num)
                                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                    [(complex_neg:complex->complex)
                                                     (a:complex);
                                                     (Cx:real->complex)
                                                     ((real_of_num:num->real)1)]
                                                   (u:(complex)list)) <
                                                   (n:num) [109];
                                            assume ~((degree:(complex)list->num)
                                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                      [(complex_neg:complex->complex)
                                                       (a:complex);
                                                       (Cx:real->complex)
                                                       ((real_of_num:num->real)1)]
                                                     (u:(complex)list)) =
                                                     0) [110];
                                            assume ~((poly:(complex)list->complex->complex)
                                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                      [(complex_neg:complex->complex)
                                                       (a:complex);
                                                       (Cx:real->complex)
                                                       ((real_of_num:num->real)1)]
                                                     (u:(complex)list)) =
                                                     (poly:(complex)list->complex->complex)
                                                     []) [111];
                                            assume (poly:(complex)list->complex->complex)
                                                   (p:(complex)list) =
                                                   (poly:(complex)list->complex->complex)
                                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                   ((poly_exp:(complex)list->num->(complex)list)
                                                   [(complex_neg:complex->complex)
                                                    (a:complex);
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)1)]
                                                   ((order:complex->(complex)list->num)
                                                   (a:complex)
                                                   (p:(complex)list)))
                                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                   [(complex_neg:complex->complex)
                                                   (a:complex);
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)1)]
                                                   (u:(complex)list))) [112];
                                            (poly:(complex)list->complex->complex)
                                            ((poly_mul:(complex)list->(complex)list->(complex)list)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             ((order:complex->(complex)list->num)
                                              (a:complex)
                                             (p:(complex)list)))
                                            ((poly_mul:(complex)list->(complex)list->(complex)list)
                                             [(complex_neg:complex->complex)
                                              (a:complex);
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)1)]
                                            (u:(complex)list))) =
                                            (poly:(complex)list->complex->complex)
                                            ((poly_mul:(complex)list->(complex)list->(complex)list)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             ((SUC:num->num)
                                             ((order:complex->(complex)list->num)
                                              (a:complex)
                                             (p:(complex)list))))
                                            (u:(complex)list)) [113]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [POLY_MUL; poly_exp; COMPLEX_MUL_AC; FUN_EQ_THM]),10,16,18,48,47,44,43,112,111,110,109;
                                            (poly:(complex)list->complex->complex)
                                            (p:(complex)list) =
                                            (poly:(complex)list->complex->complex)
                                            ((poly_mul:(complex)list->(complex)list->(complex)list)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             ((SUC:num->num)
                                             ((order:complex->(complex)list->num)
                                              (a:complex)
                                             (p:(complex)list))))
                                            (u:(complex)list)) [114]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,16,18,48,47,44,43,112,111,110,109,113;
                                            ?(q:(complex)list).
                                                (poly:(complex)list->complex->complex)
                                                (p:(complex)list) =
                                                (poly:(complex)list->complex->complex)
                                                ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                 ((poly_exp:(complex)list->num->(complex)list)
                                                  [(complex_neg:complex->complex)
                                                   (a:complex);
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)1)]
                                                 ((SUC:num->num)
                                                 ((order:complex->(complex)list->num)
                                                  (a:complex)
                                                 (p:(complex)list))))
                                                (q:(complex)list)) [115]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:complex list")),10,16,18,48,47,44,43,112,111,110,109,114;
                                            ~(poly_divides:(complex)list->(complex)list->bool)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             ((SUC:num->num)
                                             ((order:complex->(complex)list->num)
                                              (a:complex)
                                             (p:(complex)list))))
                                             (p:(complex)list)
                                            ==> (F:bool) [116]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),10,16,18,48,47,44,43,112,111,110,109,115;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(poly_divides:(complex)list->(complex)list->bool)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((SUC:num->num)\n ((order:complex->(complex)list->num) (a:complex) (p:(complex)list))))\n (p:(complex)list)")),10,16,18,48,47,45,44,43,112,111,110,109,116;
                                          ~(?(q:(complex)list).
                                                (s:(complex)list) =
                                                (poly_mul:(complex)list->(complex)list->(complex)list)
                                                [(complex_neg:complex->complex)
                                                 (a:complex);
                                                 (Cx:real->complex)
                                                 ((real_of_num:num->real)1)]
                                                (q:(complex)list)) [117]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:complex list") SUBST_ALL_TAC)),10,16,18,48,47,45,44,43,51,57,93,101,108;
                                          ~((s:(complex)list) = []) /\
                                          ~(?(q:(complex)list).
                                                (s:(complex)list) =
                                                (poly_mul:(complex)list->(complex)list->(complex)list)
                                                [(complex_neg:complex->complex)
                                                 (a:complex);
                                                 (Cx:real->complex)
                                                 ((real_of_num:num->real)1)]
                                                (q:(complex)list)) [118]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,16,18,48,47,45,44,43,51,57,93,101,107,117;
                                          (poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                          (a:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)
                                          ==> (F:bool) [119]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_LINEAR_DIVIDES; DE_MORGAN_THM]),10,16,18,48,47,45,44,43,51,57,93,101,118;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "poly s a = Cx (&0)")),10,16,18,48,47,45,44,43,51,57,93,101,106,119;
                                        ~((z:complex) = (a:complex)) [120]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),10,16,18,48,47,45,44,43,51,57,93,101,104,105;
                                        ~((complex_add:complex->complex->complex)
                                          ((complex_neg:complex->complex)
                                          (a:complex))
                                          ((complex_mul:complex->complex->complex)
                                           (z:complex)
                                          ((Cx:real->complex)
                                          ((real_of_num:num->real)1))) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)) [121]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "((complex_add:complex->complex->complex)\n ((complex_neg:complex->complex) (a:complex))\n ((complex_mul:complex->complex->complex) (z:complex)\n ((Cx:real->complex) ((real_of_num:num->real)1))) =\n (Cx:real->complex) ((real_of_num:num->real)0)) =\n(z:complex) =\n(a:complex)")]),10,16,18,48,47,45,44,43,51,57,93,101,104,120;
                                        ~((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                          (z:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)) [122]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),10,16,18,48,47,45,44,43,51,57,93,101,104,121;
                                        (poly:(complex)list->complex->complex)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                        (z:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0) \/
                                        (poly:(complex)list->complex->complex)
                                        (r:(complex)list)
                                        (z:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0)
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [123]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> (a \\/ b ==> b)"))),10,16,18,48,47,45,44,43,51,57,93,101,104,122;
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          ((poly_exp:(complex)list->num->(complex)list)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          ((order:complex->(complex)list->num)
                                           (a:complex)
                                          (p:(complex)list)))
                                         (z:complex))
                                         ((Cx:real->complex)
                                         ((real_of_num:num->real)0)) =
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)0)
                                         ==> (complex_mul:complex->complex->complex)
                                             ((poly:(complex)list->complex->complex)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             (z:complex))
                                             ((poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                             (z:complex)) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0))
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [124]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_ENTIRE]),10,16,18,48,47,45,44,43,51,57,93,101,104,123;
                                        ((poly:(complex)list->complex->complex)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          ((poly_exp:(complex)list->num->(complex)list)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          ((order:complex->(complex)list->num)
                                           (a:complex)
                                          (p:(complex)list)))
                                         (s:(complex)list))
                                         (z:complex) =
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)0)
                                         ==> (poly:(complex)list->complex->complex)
                                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             (r:(complex)list))
                                             (z:complex) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0))
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [125]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [POLY_MUL; COMPLEX_MUL_RID]),10,16,18,48,47,45,44,43,51,57,93,101,104,124;
                                        ((poly:(complex)list->complex->complex)
                                         (p:(complex)list)
                                         (z:complex) =
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)0)
                                         ==> (poly:(complex)list->complex->complex)
                                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                                              [(complex_neg:complex->complex)
                                               (a:complex);
                                               (Cx:real->complex)
                                               ((real_of_num:num->real)1)]
                                             (r:(complex)list))
                                             (z:complex) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0))
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [126]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,16,18,48,47,45,44,43,51,57,93,101,104,125;
                                        (!(x:complex).
                                             (poly:(complex)list->complex->complex)
                                             (p:(complex)list)
                                             (x:complex) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0)
                                             ==> (poly:(complex)list->complex->complex)
                                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                  [(complex_neg:complex->complex)
                                                   (a:complex);
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)1)]
                                                 (r:(complex)list))
                                                 (x:complex) =
                                                 (Cx:real->complex)
                                                 ((real_of_num:num->real)0))
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (z:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [127]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:complex")))),10,16,18,48,47,45,44,43,51,57,93,101,104,126;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!(x:complex).\n    (poly:(complex)list->complex->complex) (p:(complex)list) (x:complex) =\n    (Cx:real->complex) ((real_of_num:num->real)0)\n    ==> (poly:(complex)list->complex->complex)\n        ((poly_mul:(complex)list->(complex)list->(complex)list)\n         [(complex_neg:complex->complex) (a:complex);\n          (Cx:real->complex) ((real_of_num:num->real)1)]\n        (r:(complex)list))\n        (x:complex) =\n        (Cx:real->complex) ((real_of_num:num->real)0)")),10,16,18,49,48,47,45,44,43,51,57,93,101,104,127;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,16,18,49,48,47,45,44,43,51,57,93,101,103;
                                    !(x:complex).
                                        (poly:(complex)list->complex->complex)
                                        (s:(complex)list)
                                        (x:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0)
                                        ==> (poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                            (x:complex) =
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)0) [128]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),10,16,18,49,48,47,45,44,43,51,57,93,101,102;
                                    !(u:(complex)list).
                                        (poly:(complex)list->complex->complex)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         (r:(complex)list)
                                        ((degree:(complex)list->num)
                                        (s:(complex)list))) =
                                        (poly:(complex)list->complex->complex)
                                        ((poly_mul:(complex)list->(complex)list->(complex)list)
                                         (s:(complex)list)
                                        (u:(complex)list))
                                        ==> (?(q:(complex)list).
                                                 (poly:(complex)list->complex->complex)
                                                 ((poly_exp:(complex)list->num->(complex)list)
                                                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                   [(complex_neg:complex->complex)
                                                    (a:complex);
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)1)]
                                                  (r:(complex)list))
                                                 (n:num)) =
                                                 (poly:(complex)list->complex->complex)
                                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                                  (p:(complex)list)
                                                 (q:(complex)list))) [129]
                                    proof
                                      let u be (complex)list;
                                      assume (poly:(complex)list->complex->complex)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              (r:(complex)list)
                                             ((degree:(complex)list->num)
                                             (s:(complex)list))) =
                                             (poly:(complex)list->complex->complex)
                                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                                              (s:(complex)list)
                                             (u:(complex)list)) [130];
                                      !(z:complex).
                                          (complex_mul:complex->complex->complex)
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            [(complex_neg:complex->complex)
                                             (a:complex);
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)1)]
                                           (z:complex))
                                          (n:num))
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                           (z:complex))
                                          (n:num)) =
                                          (complex_mul:complex->complex->complex)
                                          ((complex_mul:complex->complex->complex)
                                           ((complex_pow:complex->num->complex)
                                            ((poly:(complex)list->complex->complex)
                                             [(complex_neg:complex->complex)
                                              (a:complex);
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)1)]
                                            (z:complex))
                                           ((order:complex->(complex)list->num)
                                            (a:complex)
                                           (p:(complex)list)))
                                          ((poly:(complex)list->complex->complex)
                                           (s:(complex)list)
                                          (z:complex)))
                                          ((complex_mul:complex->complex->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (u:(complex)list)
                                           (z:complex))
                                          ((complex_mul:complex->complex->complex)
                                           ((complex_pow:complex->num->complex)
                                            ((poly:(complex)list->complex->complex)
                                             [(complex_neg:complex->complex)
                                              (a:complex);
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)1)]
                                            (z:complex))
                                           ((n:num) -
                                            (order:complex->(complex)list->num)
                                            (a:complex)
                                            (p:(complex)list)))
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                           (z:complex))
                                          ((n:num) -
                                           (degree:(complex)list->num)
                                           (s:(complex)list))))) [131]
                                      proof
                                        let z be complex;
                                        (complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (z:complex))
                                        (n:num) =
                                        (complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (z:complex))
                                        ((n:num) -
                                         (degree:(complex)list->num)
                                         (s:(complex)list) +
                                         (degree:(complex)list->num)
                                         (s:(complex)list)) [132]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUB_ADD; LT_IMP_LE]),10,16,18,49,48,47,45,44,43,51,57,93,101,130;
                                        (complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (z:complex))
                                        (n:num) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        ((n:num) -
                                         (degree:(complex)list->num)
                                         (s:(complex)list)))
                                        ((poly:(complex)list->complex->complex)
                                         ((poly_exp:(complex)list->num->(complex)list)
                                          (r:(complex)list)
                                         ((degree:(complex)list->num)
                                         (s:(complex)list)))
                                        (z:complex)) [133]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [POLY_EXP; GSYM COMPLEX_POW_ADD]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,132;
                                        (complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (z:complex))
                                        (n:num) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        ((n:num) -
                                         (degree:(complex)list->num)
                                         (s:(complex)list)))
                                        ((poly:(complex)list->complex->complex)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          (s:(complex)list)
                                         (u:(complex)list))
                                        (z:complex)) [134]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC
  (SYM
     (ASSUME
        (parse_term
           "(poly:(complex)list->complex->complex)\n((poly_exp:(complex)list->num->(complex)list) (r:(complex)list)\n((degree:(complex)list->num) (s:(complex)list))) =\n(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list) (s:(complex)list)\n(u:(complex)list))")))),10,16,18,49,48,47,45,44,43,51,57,93,101,130,133;
                                        (complex_pow:complex->num->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (z:complex))
                                        (n:num) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        ((n:num) -
                                         (degree:(complex)list->num)
                                         (s:(complex)list)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                         (z:complex))
                                        ((poly:(complex)list->complex->complex)
                                         (u:(complex)list)
                                        (z:complex))) [135]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM POLY_MUL]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,134;
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        (n:num))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        (n:num)) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        (n:num))
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           (r:(complex)list)
                                          (z:complex))
                                         ((n:num) -
                                          (degree:(complex)list->num)
                                          (s:(complex)list)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                         (z:complex))
                                        ((poly:(complex)list->complex->complex)
                                         (u:(complex)list)
                                        (z:complex)))) [136]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),10,16,18,49,48,47,45,44,43,51,57,93,101,130,135;
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        (n:num))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        (n:num)) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        ((n:num) -
                                         (order:complex->(complex)list->num)
                                         (a:complex)
                                         (p:(complex)list) +
                                         (order:complex->(complex)list->num)
                                         (a:complex)
                                         (p:(complex)list)))
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           (r:(complex)list)
                                          (z:complex))
                                         ((n:num) -
                                          (degree:(complex)list->num)
                                          (s:(complex)list)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                         (z:complex))
                                        ((poly:(complex)list->complex->complex)
                                         (u:(complex)list)
                                        (z:complex)))) [137]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,136;
                                        (complex_mul:complex->complex->complex)
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        (n:num))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                        (n:num)) =
                                        (complex_mul:complex->complex->complex)
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           [(complex_neg:complex->complex)
                                            (a:complex);
                                            (Cx:real->complex)
                                            ((real_of_num:num->real)1)]
                                          (z:complex))
                                         ((n:num) -
                                          (order:complex->(complex)list->num)
                                          (a:complex)
                                          (p:(complex)list)))
                                        ((complex_pow:complex->num->complex)
                                         ((poly:(complex)list->complex->complex)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (z:complex))
                                        ((order:complex->(complex)list->num)
                                         (a:complex)
                                        (p:(complex)list))))
                                        ((complex_mul:complex->complex->complex)
                                         ((complex_pow:complex->num->complex)
                                          ((poly:(complex)list->complex->complex)
                                           (r:(complex)list)
                                          (z:complex))
                                         ((n:num) -
                                          (degree:(complex)list->num)
                                          (s:(complex)list)))
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                         (z:complex))
                                        ((poly:(complex)list->complex->complex)
                                         (u:(complex)list)
                                        (z:complex)))) [138]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_POW_ADD]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,137;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (ap:complex) (s:complex))\n((complex_mul:complex->complex->complex) (u:complex)\n((complex_mul:complex->complex->complex) (anp:complex) (rns:complex))) =\n(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (anp:complex) (ap:complex))\n((complex_mul:complex->complex->complex) (rns:complex)\n((complex_mul:complex->complex->complex) (s:complex) (u:complex)))")]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,138;
                                      !(x:complex).
                                          (complex_mul:complex->complex->complex)
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            [(complex_neg:complex->complex)
                                             (a:complex);
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)1)]
                                           (x:complex))
                                          (n:num))
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                           (x:complex))
                                          (n:num)) =
                                          (complex_mul:complex->complex->complex)
                                          ((complex_mul:complex->complex->complex)
                                           ((complex_pow:complex->num->complex)
                                            ((poly:(complex)list->complex->complex)
                                             [(complex_neg:complex->complex)
                                              (a:complex);
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)1)]
                                            (x:complex))
                                           ((order:complex->(complex)list->num)
                                            (a:complex)
                                           (p:(complex)list)))
                                          ((poly:(complex)list->complex->complex)
                                           (s:(complex)list)
                                          (x:complex)))
                                          ((complex_mul:complex->complex->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (u:(complex)list)
                                           (x:complex))
                                          ((complex_mul:complex->complex->complex)
                                           ((complex_pow:complex->num->complex)
                                            ((poly:(complex)list->complex->complex)
                                             [(complex_neg:complex->complex)
                                              (a:complex);
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)1)]
                                            (x:complex))
                                           ((n:num) -
                                            (order:complex->(complex)list->num)
                                            (a:complex)
                                            (p:(complex)list)))
                                          ((complex_pow:complex->num->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                           (x:complex))
                                          ((n:num) -
                                           (degree:(complex)list->num)
                                           (s:(complex)list))))) [139]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),10,16,18,49,48,47,45,44,43,51,57,93,101,130,131;
                                      (poly:(complex)list->complex->complex)
                                      ((poly_exp:(complex)list->num->(complex)list)
                                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       (r:(complex)list))
                                      (n:num)) =
                                      (poly:(complex)list->complex->complex)
                                      ((poly_mul:(complex)list->(complex)list->(complex)list)
                                       (p:(complex)list)
                                      ((poly_mul:(complex)list->(complex)list->(complex)list)
                                       (u:(complex)list)
                                      ((poly_mul:(complex)list->(complex)list->(complex)list)
                                       ((poly_exp:(complex)list->num->(complex)list)
                                        [(complex_neg:complex->complex)
                                         (a:complex);
                                         (Cx:real->complex)
                                         ((real_of_num:num->real)1)]
                                       ((n:num) -
                                        (order:complex->(complex)list->num)
                                        (a:complex)
                                        (p:(complex)list)))
                                      ((poly_exp:(complex)list->num->(complex)list)
                                       (r:(complex)list)
                                      ((n:num) -
                                       (degree:(complex)list->num)
                                       (s:(complex)list)))))) [140]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL; POLY_EXP; COMPLEX_POW_MUL]),10,16,18,49,48,47,45,44,43,51,57,93,101,130,139;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) (u:(complex)list)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_exp:(complex)list->num->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n ((n:num) -\n  (order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n((poly_exp:(complex)list->num->(complex)list) (r:(complex)list)\n((n:num) - (degree:(complex)list->num) (s:(complex)list))))")),10,16,18,49,48,47,45,44,43,51,57,93,101,130,140;
                                    (?(q:(complex)list).
                                         (poly:(complex)list->complex->complex)
                                         ((poly_exp:(complex)list->num->(complex)list)
                                          (r:(complex)list)
                                         ((degree:(complex)list->num)
                                         (s:(complex)list))) =
                                         (poly:(complex)list->complex->complex)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          (s:(complex)list)
                                         (q:(complex)list)))
                                    ==> (?(q:(complex)list).
                                             (poly:(complex)list->complex->complex)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              ((poly_mul:(complex)list->(complex)list->(complex)list)
                                               [(complex_neg:complex->complex)
                                                (a:complex);
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)1)]
                                              (r:(complex)list))
                                             (n:num)) =
                                             (poly:(complex)list->complex->complex)
                                             ((poly_mul:(complex)list->(complex)list->(complex)list)
                                              (p:(complex)list)
                                             (q:(complex)list))) [141]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:complex list") ASSUME_TAC)),10,16,18,49,48,47,45,44,43,51,57,93,101,129;
                                    (poly_divides:(complex)list->(complex)list->bool)
                                    (s:(complex)list)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     (r:(complex)list)
                                    ((degree:(complex)list->num)
                                    (s:(complex)list)))
                                    ==> (poly_divides:(complex)list->(complex)list->bool)
                                        (p:(complex)list)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) [142]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),10,16,18,49,48,47,45,44,43,51,57,93,101,141;
                                    ((!(x:complex).
                                          (poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                          (x:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)
                                          ==> (poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                              (x:complex) =
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)0))
                                     ==> (poly_divides:(complex)list->(complex)list->bool)
                                         (s:(complex)list)
                                         ((poly_exp:(complex)list->num->(complex)list)
                                          (r:(complex)list)
                                         ((degree:(complex)list->num)
                                         (s:(complex)list))))
                                    ==> (poly_divides:(complex)list->(complex)list->bool)
                                        (p:(complex)list)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) [143]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),10,16,18,49,48,47,45,44,43,51,57,93,101,128,142;
                                    ((!(x:complex).
                                          (poly:(complex)list->complex->complex)
                                          (s:(complex)list)
                                          (x:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)
                                          ==> (poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                              (x:complex) =
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)0)) /\
                                     (degree:(complex)list->num)
                                     (s:(complex)list) =
                                     (degree:(complex)list->num)
                                     (s:(complex)list)
                                     ==> (poly_divides:(complex)list->(complex)list->bool)
                                         (s:(complex)list)
                                         ((poly_exp:(complex)list->num->(complex)list)
                                          (r:(complex)list)
                                         ((degree:(complex)list->num)
                                         (s:(complex)list))))
                                    ==> (poly_divides:(complex)list->(complex)list->bool)
                                        (p:(complex)list)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) [144]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,16,18,49,48,47,45,44,43,51,57,93,101,143;
                                    (!(p:(complex)list) (q:(complex)list).
                                         (!(x:complex).
                                              (poly:(complex)list->complex->complex)
                                              (p:(complex)list)
                                              (x:complex) =
                                              (Cx:real->complex)
                                              ((real_of_num:num->real)0)
                                              ==> (poly:(complex)list->complex->complex)
                                                  (q:(complex)list)
                                                  (x:complex) =
                                                  (Cx:real->complex)
                                                  ((real_of_num:num->real)0)) /\
                                         (degree:(complex)list->num)
                                         (p:(complex)list) =
                                         (degree:(complex)list->num)
                                         (s:(complex)list)
                                         ==> (poly_divides:(complex)list->(complex)list->bool)
                                             (p:(complex)list)
                                             ((poly_exp:(complex)list->num->(complex)list)
                                              (q:(complex)list)
                                             ((degree:(complex)list->num)
                                             (s:(complex)list))))
                                    ==> (poly_divides:(complex)list->(complex)list->bool)
                                        (p:(complex)list)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) [145]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "s:complex list"; parse_term "r:complex list"]))),10,16,18,49,48,47,45,44,43,51,57,93,101,144;
                                    ((degree:(complex)list->num)
                                     (s:(complex)list) <
                                     (n:num)
                                     ==> (!(p:(complex)list) 
                                              (q:(complex)list).
                                              (!(x:complex).
                                                   (poly:(complex)list->complex->complex)
                                                   (p:(complex)list)
                                                   (x:complex) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0)
                                                   ==> (poly:(complex)list->complex->complex)
                                                       (q:(complex)list)
                                                       (x:complex) =
                                                       (Cx:real->complex)
                                                       ((real_of_num:num->real)0)) /\
                                              (degree:(complex)list->num)
                                              (p:(complex)list) =
                                              (degree:(complex)list->num)
                                              (s:(complex)list) /\
                                              ~((degree:(complex)list->num)
                                                (s:(complex)list) =
                                                0)
                                              ==> (poly_divides:(complex)list->(complex)list->bool)
                                                  (p:(complex)list)
                                                  ((poly_exp:(complex)list->num->(complex)list)
                                                   (q:(complex)list)
                                                  ((degree:(complex)list->num)
                                                  (s:(complex)list)))))
                                    ==> (poly_divides:(complex)list->(complex)list->bool)
                                        (p:(complex)list)
                                        ((poly_exp:(complex)list->num->(complex)list)
                                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                                          [(complex_neg:complex->complex)
                                           (a:complex);
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1)]
                                         (r:(complex)list))
                                        (n:num)) [146]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,16,18,49,48,47,45,44,43,51,57,93,101,145;
                                    (poly_divides:(complex)list->(complex)list->bool)
                                    (p:(complex)list)
                                    ((poly_exp:(complex)list->num->(complex)list)
                                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                                      [(complex_neg:complex->complex)
                                       (a:complex);
                                       (Cx:real->complex)
                                       ((real_of_num:num->real)1)]
                                     (r:(complex)list))
                                    (n:num)) [147]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "degree s")))),4,10,16,18,49,48,47,45,44,43,51,57,93,101,146;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,10,16,18,49,48,47,45,44,43,51,57,93,101,147;
                                  (poly_divides:(complex)list->(complex)list->bool)
                                  (p:(complex)list)
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                                    [(complex_neg:complex->complex)
                                     (a:complex);
                                     (Cx:real->complex)
                                     ((real_of_num:num->real)1)]
                                   (r:(complex)list))
                                  (n:num)) [148]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "degree s < n") ASSUME_TAC),4,10,16,18,49,48,47,45,44,43,51,57,93,99,100;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,10,16,18,49,48,47,45,44,43,51,57,93,148;
                                (poly_divides:(complex)list->(complex)list->bool)
                                (p:(complex)list)
                                ((poly_exp:(complex)list->num->(complex)list)
                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                  [(complex_neg:complex->complex)
                                   (a:complex);
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)1)]
                                 (r:(complex)list))
                                (n:num)) [149]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "degree s = 0")),4,10,16,18,49,48,47,45,44,43,51,57,58,92;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,10,16,18,49,48,47,45,44,43,51,57,149;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(poly s = poly [])") ASSUME_TAC),4,10,16,18,49,48,47,45,44,43,51,55,56;
                            (?(q:(complex)list).
                                 (poly:(complex)list->complex->complex)
                                 (p:(complex)list) =
                                 (poly:(complex)list->complex->complex)
                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                  ((poly_exp:(complex)list->num->(complex)list)
                                   [(complex_neg:complex->complex)
                                    (a:complex);
                                    (Cx:real->complex)
                                    ((real_of_num:num->real)1)]
                                  ((order:complex->(complex)list->num)
                                   (a:complex)
                                  (p:(complex)list)))
                                 (q:(complex)list)))
                            ==> (poly_divides:(complex)list->(complex)list->bool)
                                (p:(complex)list)
                                ((poly_exp:(complex)list->num->(complex)list)
                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                  [(complex_neg:complex->complex)
                                   (a:complex);
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)1)]
                                 (r:(complex)list))
                                (n:num)) [150]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") ASSUME_TAC)),4,10,16,18,49,48,47,45,44,43,50;
                            (poly_divides:(complex)list->(complex)list->bool)
                            ((poly_exp:(complex)list->num->(complex)list)
                             [(complex_neg:complex->complex)
                              (a:complex);
                              (Cx:real->complex)
                              ((real_of_num:num->real)1)]
                            ((order:complex->(complex)list->num)
                             (a:complex)
                            (p:(complex)list)))
                            (p:(complex)list)
                            ==> (poly_divides:(complex)list->(complex)list->bool)
                                (p:(complex)list)
                                ((poly_exp:(complex)list->num->(complex)list)
                                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                                  [(complex_neg:complex->complex)
                                   (a:complex);
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)1)]
                                 (r:(complex)list))
                                (n:num)) [151]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [divides]),4,10,16,18,49,48,47,45,44,43,150;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(poly_divides:(complex)list->(complex)list->bool)\n((poly_exp:(complex)list->num->(complex)list)\n [(complex_neg:complex->complex) (a:complex);\n  (Cx:real->complex) ((real_of_num:num->real)1)]\n((order:complex->(complex)list->num) (a:complex) (p:(complex)list)))\n(p:(complex)list)")),4,10,16,18,49,48,47,46,45,44,43,151;
                          (?(q':(complex)list).
                               (q:(complex)list) =
                               (poly_mul:(complex)list->(complex)list->(complex)list)
                               [(complex_neg:complex->complex)
                                (a:complex);
                                (Cx:real->complex)
                                ((real_of_num:num->real)1)]
                               (q':(complex)list))
                          ==> (poly_divides:(complex)list->(complex)list->bool)
                              (p:(complex)list)
                              ((poly_exp:(complex)list->num->(complex)list)
                               (q:(complex)list)
                              (n:num)) [152]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:complex list") SUBST_ALL_TAC)),4,10,16,18,22,21,20,25,24,27,41,42;
                          (q:(complex)list) = [] \/
                          (?(q':(complex)list).
                               (q:(complex)list) =
                               (poly_mul:(complex)list->(complex)list->(complex)list)
                               [(complex_neg:complex->complex)
                                (a:complex);
                                (Cx:real->complex)
                                ((real_of_num:num->real)1)]
                               (q':(complex)list))
                          ==> (poly_divides:(complex)list->(complex)list->bool)
                              (p:(complex)list)
                              ((poly_exp:(complex)list->num->(complex)list)
                               (q:(complex)list)
                              (n:num)) [153]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,18,22,21,20,25,24,27,41,152;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,10,16,18,22,21,20,25,24,27,41,153;
                        (q:(complex)list) = [] \/
                        (?(q':(complex)list).
                             (q:(complex)list) =
                             (poly_mul:(complex)list->(complex)list->(complex)list)
                             [(complex_neg:complex->complex)
                              (a:complex);
                              (Cx:real->complex)
                              ((real_of_num:num->real)1)]
                             (q':(complex)list))
                        ==> (poly_divides:(complex)list->(complex)list->bool)
                            (p:(complex)list)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) [154]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:complex list = []")),4,10,16,18,22,21,20,25,24,27,28,40;
                        (poly:(complex)list->complex->complex)
                        (q:(complex)list)
                        (a:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0)
                        ==> (poly_divides:(complex)list->(complex)list->bool)
                            (p:(complex)list)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) [155]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [POLY_LINEAR_DIVIDES]),4,10,16,18,22,21,20,25,24,27,154;
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (a:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)
                         ==> (poly:(complex)list->complex->complex)
                             (q:(complex)list)
                             (a:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0))
                        ==> (poly_divides:(complex)list->(complex)list->bool)
                            (p:(complex)list)
                            ((poly_exp:(complex)list->num->(complex)list)
                             (q:(complex)list)
                            (n:num)) [156]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "poly p a = Cx(&0)")]),4,10,16,18,22,21,20,25,24,27,155;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "a:complex")))),4,10,16,18,22,21,20,25,24,27,156;
                      (order:complex->(complex)list->num) (a:complex)
                      (p:(complex)list) <=
                      (degree:(complex)list->num) (p:(complex)list)
                      ==> (poly_divides:(complex)list->(complex)list->bool)
                          (p:(complex)list)
                          ((poly_exp:(complex)list->num->(complex)list)
                           (q:(complex)list)
                          (n:num)) [157]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,18,22,21,20,25,24,26;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "a:complex"))) (MATCH_MP ORDER_DEGREE))),4,10,16,18,22,21,20,25,24,157;
                    (poly_divides:(complex)list->(complex)list->bool)
                    ((poly_exp:(complex)list->num->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((order:complex->(complex)list->num) (a:complex)
                    (p:(complex)list)))
                    (p:(complex)list) /\
                    ~(poly_divides:(complex)list->(complex)list->bool)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((SUC:num->num)
                     ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list))))
                     (p:(complex)list)
                    ==> (poly_divides:(complex)list->(complex)list->bool)
                        (p:(complex)list)
                        ((poly_exp:(complex)list->num->(complex)list)
                         (q:(complex)list)
                        (n:num)) [158]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,16,18,22,21,20,23;
                    ((poly_divides:(complex)list->(complex)list->bool)
                     ((poly_exp:(complex)list->num->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list)))
                     (p:(complex)list) /\
                     ~(poly_divides:(complex)list->(complex)list->bool)
                      ((poly_exp:(complex)list->num->(complex)list)
                       [(complex_neg:complex->complex) (a:complex);
                        (Cx:real->complex) ((real_of_num:num->real)1)]
                      ((SUC:num->num)
                      ((order:complex->(complex)list->num) (a:complex)
                      (p:(complex)list))))
                      (p:(complex)list)) =
                    ((order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list) =
                     (order:complex->(complex)list->num) (a:complex)
                     (p:(complex)list) /\
                     ~((poly:(complex)list->complex->complex)
                       (p:(complex)list) =
                       (poly:(complex)list->complex->complex) []))
                    ==> (poly_divides:(complex)list->(complex)list->bool)
                        (p:(complex)list)
                        ((poly_exp:(complex)list->num->(complex)list)
                         (q:(complex)list)
                        (n:num)) [159]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,18,22,21,20,158;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:complex list";
     parse_term "a:complex";
     parse_term "order a p"] ORDER)),4,10,16,18,22,21,20,159;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,10,16,18,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,16,17;
              (poly:(complex)list->complex->complex) (p:(complex)list) =
              (poly:(complex)list->complex->complex) [] \/
              ~((order:complex->(complex)list->num) (a:complex)
                (p:(complex)list) =
                0)
              ==> (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)
                       ==> (poly:(complex)list->complex->complex)
                           (q:(complex)list)
                           (x:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) /\
                  (degree:(complex)list->num) (p:(complex)list) =
                  (n:num) /\
                  ~((n:num) = 0)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [160]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),4,10,11,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ORDER_ROOT]),4,10,160;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th))),4,9;
          (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
          ~((n:num) = 0)
          ==> (poly_divides:(complex)list->(complex)list->bool)
              (p:(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              (n:num)) [161]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "a:complex") MP_TAC)),4,7,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),4,7,161;
        ~(?(a:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (a:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
            (degree:(complex)list->num) (p:(complex)list) = (n:num) /\
            ~((n:num) = 0)
        ==> (poly_divides:(complex)list->(complex)list->bool)
            (p:(complex)list)
            ((poly_exp:(complex)list->num->(complex)list)
             (q:(complex)list)
            (n:num)) [162]
        proof
          assume ~(?(a:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (a:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) [163];
          !(k:complex) (zeros:(complex)list).
              ~((k:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)) /\
              (ALL:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   (b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              (zeros:(complex)list) /\
              (p:(complex)list) =
              (CONS:complex->(complex)list->(complex)list) (k:complex)
              (zeros:(complex)list)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [164]
          proof
            let k be complex;
            let zeros be (complex)list;
            (p:(complex)list) =
            (CONS:complex->(complex)list->(complex)list) (k:complex)
            (zeros:(complex)list)
            ==> (ALL:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     (b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                (zeros:(complex)list)
            ==> ~((k:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (poly_divides:(complex)list->(complex)list->bool)
                (p:(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 (q:(complex)list)
                (n:num)) [165]
            proof
              assume (p:(complex)list) =
                     (CONS:complex->(complex)list->(complex)list)
                     (k:complex)
                     (zeros:(complex)list) [166];
              assume (ALL:(complex->bool)->(complex)list->bool)
                     (\(b:complex).
                          (b:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))
                     (zeros:(complex)list) [167];
              assume ~((k:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) [168];
              !(z:complex).
                  (poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num))
                  (z:complex) =
                  (complex_mul:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (k:complex)
                   (zeros:(complex)list))
                  (z:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    [(complex_inv:complex->complex) (k:complex)]
                   (z:complex))
                  ((poly:(complex)list->complex->complex)
                   ((poly_exp:(complex)list->num->(complex)list)
                    (q:(complex)list)
                   (n:num))
                  (z:complex))) [169]
              proof
                let z be complex;
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [COMPLEX_MUL_ASSOC;
  COMPLEX_MUL_RINV;
  COMPLEX_MUL_LID;
  poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID;
  POLY_0]),4,163,168,167,166;
              !(x:complex).
                  (poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num))
                  (x:complex) =
                  (complex_mul:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (k:complex)
                   (zeros:(complex)list))
                  (x:complex))
                  ((complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    [(complex_inv:complex->complex) (k:complex)]
                   (x:complex))
                  ((poly:(complex)list->complex->complex)
                   ((poly_exp:(complex)list->num->(complex)list)
                    (q:(complex)list)
                   (n:num))
                  (x:complex))) [170]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),4,163,168,167,166,169;
              (poly:(complex)list->complex->complex)
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              (n:num)) =
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_inv:complex->complex) (k:complex)]
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              (n:num)))) [171]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),4,163,168,167,166,170;
              ?(q':(complex)list).
                  (poly:(complex)list->complex->complex)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) =
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (p:(complex)list)
                  (q':(complex)list)) [172]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list)\n[(complex_inv:complex->complex) (k:complex)]\n((poly_exp:(complex)list->num->(complex)list) (q:(complex)list) (n:num))")),4,163,168,167,166,171;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,163,168,167,166,172;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,163,165;
          !(a:complex) (l:(complex)list).
              ~((a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)) /\
              (ALL:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   (b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              (l:(complex)list) /\
              (p:(complex)list) =
              (CONS:complex->(complex)list->(complex)list) (a:complex)
              (l:(complex)list)
              ==> (poly_divides:(complex)list->(complex)list->bool)
                  (p:(complex)list)
                  ((poly_exp:(complex)list->num->(complex)list)
                   (q:(complex)list)
                  (n:num)) [173]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "k:complex"; parse_term "zeros:complex list"]),4,163,164;
          ~ ~(?(a:complex) (l:(complex)list).
                  ~((a:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) /\
                  (ALL:(complex->bool)->(complex)list->bool)
                  (\(b:complex).
                       (b:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))
                  (l:(complex)list) /\
                  (p:(complex)list) =
                  (CONS:complex->(complex)list->(complex)list)
                  (a:complex)
                  (l:(complex)list))
          ==> (poly_divides:(complex)list->(complex)list->bool)
              (p:(complex)list)
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              (n:num)) [174]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,163,173;
          (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          ((poly_exp:(complex)list->num->(complex)list)
           (q:(complex)list)
          (n:num)) [175] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ONCE_REWRITE_RULE [TAUT (parse_term "a ==> b <=> ~b ==> ~a")]
           FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT)))),4,163,174;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,163,175;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?a. poly p a = Cx(&0)")),4,6,162;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:complex list"; parse_term "q:complex list"]),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let NULLSTELLENSATZ_UNIVARIATE = Miz3_inline.prove
 (`!p q. (!x. (poly p x = Cx(&0)) ==> (poly q x = Cx(&0))) <=>
         p divides (q exp (degree p)) \/
         ((poly p = poly []) /\ (poly q = poly []))`,
  ("@binding:Complex/quelim.ml:122:4:NULLSTELLENSATZ_UNIVARIATE:0", {miz|!(p:(complex)list) (q:(complex)list).
    (!(x:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)
         ==> (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     (p:(complex)list)
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     ((degree:(complex)list->num) (p:(complex)list))) \/
     (poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] /\
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [1]
proof
  let p q be (complex)list;
  (poly:(complex)list->complex->complex) (p:(complex)list) =
  (poly:(complex)list->complex->complex) []
  ==> (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((poly_divides:(complex)list->(complex)list->bool)
       (p:(complex)list)
       ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
       ((degree:(complex)list->num) (p:(complex)list))) \/
       (poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] /\
       (poly:(complex)list->complex->complex) (q:(complex)list) =
       (poly:(complex)list->complex->complex) []) [2]
  proof
    assume (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) [] [3];
    (!(x:complex).
         (poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((Cx:real->complex) ((real_of_num:num->real)1) =
     (Cx:real->complex) ((real_of_num:num->real)0) \/
     (!(x:complex).
          (poly:(complex)list->complex->complex) (q:(complex)list)
          (x:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0))) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CX_INJ; REAL_OF_NUM_EQ; ARITH]),3;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     (p:(complex)list)
     [(Cx:real->complex) ((real_of_num:num->real)1)] \/
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [5] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [divides;
  FUN_EQ_THM;
  POLY_MUL;
  poly;
  COMPLEX_MUL_LZERO;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_RID]),3,4;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     (p:(complex)list)
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     ((degree:(complex)list->num) [])) \/
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [degree; normalize; LENGTH; ARITH; poly_exp]),3,5;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     (p:(complex)list)
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     ((degree:(complex)list->num) (p:(complex)list))) \/
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP DEGREE_WELLDEF))),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly]),3,7;
  ~((poly:(complex)list->complex->complex) (p:(complex)list) =
    (poly:(complex)list->complex->complex) [])
  ==> (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((poly_divides:(complex)list->(complex)list->bool)
       (p:(complex)list)
       ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
       ((degree:(complex)list->num) (p:(complex)list))) \/
       (poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] /\
       (poly:(complex)list->complex->complex) (q:(complex)list) =
       (poly:(complex)list->complex->complex) []) [8]
  proof
    assume ~((poly:(complex)list->complex->complex) (p:(complex)list) =
             (poly:(complex)list->complex->complex) []) [9];
    (degree:(complex)list->num) (p:(complex)list) = 0
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly_divides:(complex)list->(complex)list->bool)
         (p:(complex)list)
         ((poly_exp:(complex)list->num->(complex)list)
          (q:(complex)list)
         ((degree:(complex)list->num) (p:(complex)list))) \/
         (poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] /\
         (poly:(complex)list->complex->complex) (q:(complex)list) =
         (poly:(complex)list->complex->complex) []) [10]
    proof
      assume (degree:(complex)list->num) (p:(complex)list) = 0 [11];
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(complex)list->(complex)list->bool)
           (NIL :(complex)list)) (NIL :(complex)list))))
       ((((==>) :bool->bool->bool)
         ((((=) :num->num->bool)
           ((PRE :num->num)
            ((LENGTH :(complex)list->num) (NIL :(complex)list))))
          ((NUMERAL :num->num) (_0 :num))))
        ((((=) :(complex->complex)->(complex->complex)->bool)
          ((poly :(complex)list->complex->complex)
           ((normalize :(complex)list->(complex)list)
            (NIL :(complex)list))))
         ((poly :(complex)list->complex->complex)
          (((CONS :complex->(complex)list->(complex)list)
            ((LAST :(complex)list->complex) (NIL :(complex)list)))
           (NIL :(complex)list)))))) [12]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL]),9;
      !(h:complex) (t:(complex)list).
          (~((t:(complex)list) = [])
           ==> (PRE:num->num)
               ((LENGTH:(complex)list->num) (t:(complex)list)) =
               0
           ==> (poly:(complex)list->complex->complex)
               ((normalize:(complex)list->(complex)list)
               (t:(complex)list)) =
               (poly:(complex)list->complex->complex)
               [(LAST:(complex)list->complex) (t:(complex)list)])
          ==> ~((CONS:complex->(complex)list->(complex)list)
                (h:complex)
                (t:(complex)list) =
                [])
          ==> (PRE:num->num)
              ((LENGTH:(complex)list->num)
              ((CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list))) =
              0
          ==> (poly:(complex)list->complex->complex)
              ((normalize:(complex)list->(complex)list)
              ((CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list))) =
              (poly:(complex)list->complex->complex)
              [(LAST:(complex)list->complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))] [13]
      proof
        let h be complex;
        let t be (complex)list;
        assume ~((t:(complex)list) = [])
               ==> (PRE:num->num)
                 ((LENGTH:(complex)list->num) (t:(complex)list)) =
                 0
               ==> (poly:(complex)list->complex->complex)
                 ((normalize:(complex)list->(complex)list)
                 (t:(complex)list)) =
                 (poly:(complex)list->complex->complex)
                 [(LAST:(complex)list->complex) (t:(complex)list)] [14];
        (LENGTH:(complex)list->num) (t:(complex)list) = 0
        ==> (poly:(complex)list->complex->complex)
            ((normalize:(complex)list->(complex)list)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))) =
            (poly:(complex)list->complex->complex)
            [if (t:(complex)list) = []
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)] [15]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [LENGTH_EQ_NIL; POLY_NORMALIZE]),9,14;
        (PRE:num->num)
        ((LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list))) =
        0
        ==> (poly:(complex)list->complex->complex)
            ((normalize:(complex)list->(complex)list)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))) =
            (poly:(complex)list->complex->complex)
            [(LAST:(complex)list->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))] [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; PRE; poly; LAST]),9,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL]),9,14,16;
      !(p:(complex)list).
          ~((p:(complex)list) = [])
          ==> (PRE:num->num)
              ((LENGTH:(complex)list->num) (p:(complex)list)) =
              0
          ==> (poly:(complex)list->complex->complex)
              ((normalize:(complex)list->(complex)list)
              (p:(complex)list)) =
              (poly:(complex)list->complex->complex)
              [(LAST:(complex)list->complex) (p:(complex)list)] [17]
        by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),9,12,13;
      ~((normalize:(complex)list->(complex)list) (p:(complex)list) =
        [])
      ==> (PRE:num->num)
          ((LENGTH:(complex)list->num)
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          0
      ==> (poly:(complex)list->complex->complex)
          ((normalize:(complex)list->(complex)list)
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (poly:(complex)list->complex->complex)
          [(LAST:(complex)list->complex)
           ((normalize:(complex)list->(complex)list) (p:(complex)list))] [18]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "normalize p"), (parse_term "p:complex list"))),9,17;
      ~((normalize:(complex)list->(complex)list) (p:(complex)list) =
        [])
      ==> (degree:(complex)list->num) (p:(complex)list) = 0
      ==> (poly:(complex)list->complex->complex)
          ((normalize:(complex)list->(complex)list)
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (poly:(complex)list->complex->complex)
          [(LAST:(complex)list->complex)
           ((normalize:(complex)list->(complex)list) (p:(complex)list))] [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [degree]),9,18;
      (degree:(complex)list->num) (p:(complex)list) = 0
      ==> (poly:(complex)list->complex->complex)
          ((normalize:(complex)list->(complex)list)
          ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
          (poly:(complex)list->complex->complex)
          [(LAST:(complex)list->complex)
           ((normalize:(complex)list->(complex)list) (p:(complex)list))] [20]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [POLY_NORMALIZE_ZERO]))),9,19;
      (poly:(complex)list->complex->complex)
      ((normalize:(complex)list->(complex)list)
      ((normalize:(complex)list->(complex)list) (p:(complex)list))) =
      (poly:(complex)list->complex->complex)
      [(LAST:(complex)list->complex)
       ((normalize:(complex)list->(complex)list) (p:(complex)list))] [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "degree p = 0")),9,11,20;
      (poly:(complex)list->complex->complex)
      ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
      (poly:(complex)list->complex->complex)
      [(LAST:(complex)list->complex)
       ((normalize:(complex)list->(complex)list) (p:(complex)list))] [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM POLY_NORMALIZE]),9,11,21;
      ~((LAST:(complex)list->complex)
        ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0)) /\
      (poly:(complex)list->complex->complex)
      ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
      (poly:(complex)list->complex->complex)
      [(LAST:(complex)list->complex)
       ((normalize:(complex)list->(complex)list) (p:(complex)list))] [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NORMAL_NORMALIZE; GSYM POLY_NORMALIZE_ZERO]),9,11,22;
      ?(k:complex).
          ~((k:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (poly:(complex)list->complex->complex)
          ((normalize:(complex)list->(complex)list) (p:(complex)list)) =
          (poly:(complex)list->complex->complex) [(k:complex)] [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "LAST(normalize p)")),9,11,23;
      ?(k:complex).
          ~((k:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [(k:complex)] [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "p:complex list") POLY_NORMALIZE))),9,11,24;
      !(k:complex).
          (poly:(complex)list->complex->complex) (p:(complex)list) =
          (poly:(complex)list->complex->complex) [(k:complex)]
          ==> ~((k:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (!(x:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)
                   ==> (poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (x:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) =
              (poly_divides:(complex)list->(complex)list->bool)
              (p:(complex)list)
              [(Cx:real->complex) ((real_of_num:num->real)1)] [26]
      proof
        let k be complex;
        assume (poly:(complex)list->complex->complex) (p:(complex)list) =
               (poly:(complex)list->complex->complex) [(k:complex)] [27];
        assume ~((k:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [28];
        (Cx:real->complex) ((real_of_num:num->real)1) =
        (complex_mul:complex->complex->complex) (k:complex)
        ((complex_inv:complex->complex) (k:complex)) [29]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [COMPLEX_MUL_RINV]),9,11,28,27;
        !(x:complex).
            (Cx:real->complex) ((real_of_num:num->real)1) =
            (complex_mul:complex->complex->complex) (k:complex)
            ((complex_add:complex->complex->complex)
             ((complex_inv:complex->complex) (k:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((Cx:real->complex) ((real_of_num:num->real)0)))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),9,11,28,27,29;
        !(x:complex).
            (Cx:real->complex) ((real_of_num:num->real)1) =
            (complex_mul:complex->complex->complex) (k:complex)
            ((poly:(complex)list->complex->complex)
             [(complex_inv:complex->complex) (k:complex)]
            (x:complex)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides; poly; FUN_EQ_THM; POLY_MUL]),9,11,28,27,30;
        ?(q:(complex)list).
            !(x:complex).
                (Cx:real->complex) ((real_of_num:num->real)1) =
                (complex_mul:complex->complex->complex) (k:complex)
                ((poly:(complex)list->complex->complex)
                 (q:(complex)list)
                (x:complex)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "[(complex_inv:complex->complex) (k:complex)]")),9,11,28,27,31;
        (!(x:complex).
             (complex_add:complex->complex->complex) (k:complex)
             ((complex_mul:complex->complex->complex) (x:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) =
        (?(q:(complex)list).
             !(x:complex).
                 (complex_add:complex->complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (k:complex)
                 ((complex_mul:complex->complex->complex) (x:complex)
                 ((Cx:real->complex) ((real_of_num:num->real)0))))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),9,11,28,27,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides; poly; FUN_EQ_THM; POLY_MUL]),9,11,28,27,33;
      (?(k:complex).
           ~((k:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
           (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) [(k:complex)])
      ==> (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) =
          (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          [(Cx:real->complex) ((real_of_num:num->real)1)] [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:complex") STRIP_ASSUME_TAC)),9,11,26;
      (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) =
      (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      [(Cx:real->complex) ((real_of_num:num->real)1)] [35]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?k. ~(k = Cx(&0)) /\\ (poly p = poly [k])") MP_TAC),9,11,25,34;
      (!(x:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)
           ==> (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((poly_divides:(complex)list->(complex)list->bool)
       (p:(complex)list)
       ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
       ((degree:(complex)list->num) (p:(complex)list))) \/
       (poly:(complex)list->complex->complex) (p:(complex)list) =
       (poly:(complex)list->complex->complex) [] /\
       (poly:(complex)list->complex->complex) (q:(complex)list) =
       (poly:(complex)list->complex->complex) []) [36]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_exp]),9,11,35;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),9,11,36;
    ~((degree:(complex)list->num) (p:(complex)list) = 0)
    ==> (!(x:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)
             ==> (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) =
        ((poly_divides:(complex)list->(complex)list->bool)
         (p:(complex)list)
         ((poly_exp:(complex)list->num->(complex)list)
          (q:(complex)list)
         ((degree:(complex)list->num) (p:(complex)list))) \/
         (poly:(complex)list->complex->complex) (p:(complex)list) =
         (poly:(complex)list->complex->complex) [] /\
         (poly:(complex)list->complex->complex) (q:(complex)list) =
         (poly:(complex)list->complex->complex) []) [37]
    proof
      assume ~((degree:(complex)list->num) (p:(complex)list) = 0) [38];
      ((!(x:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (poly:(complex)list->complex->complex)
                (q:(complex)list)
                (x:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
       ==> (poly_divides:(complex)list->(complex)list->bool)
           (p:(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            (q:(complex)list)
           ((degree:(complex)list->num) (p:(complex)list))))
      ==> (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) =
          (poly_divides:(complex)list->(complex)list->bool)
          (p:(complex)list)
          ((poly_exp:(complex)list->num->(complex)list)
           (q:(complex)list)
          ((degree:(complex)list->num) (p:(complex)list))) [39]
      proof
        assume (!(x:complex).
                  (poly:(complex)list->complex->complex)
                  (p:(complex)list)
                  (x:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)
                  ==> (poly:(complex)list->complex->complex)
                      (q:(complex)list)
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
               ==> (poly_divides:(complex)list->(complex)list->bool)
                 (p:(complex)list)
                 ((poly_exp:(complex)list->num->(complex)list)
                  (q:(complex)list)
                 ((degree:(complex)list->num) (p:(complex)list))) [40];
        !(z:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (poly_divides:(complex)list->(complex)list->bool)
                (p:(complex)list)
                ((poly_exp:(complex)list->num->(complex)list)
                 (q:(complex)list)
                ((degree:(complex)list->num) (p:(complex)list)))
            ==> (poly:(complex)list->complex->complex)
                (q:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0) [41]
        proof
          let z be complex;
          assume (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (z:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0) [42];
          !(q':(complex)list).
              (poly:(complex)list->complex->complex)
              ((poly_exp:(complex)list->num->(complex)list)
               (q:(complex)list)
              ((degree:(complex)list->num) (p:(complex)list)))
              (z:complex) =
              (complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (z:complex))
              ==> (poly:(complex)list->complex->complex)
                  (q:(complex)list)
                  (z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0) [43]
          proof
            let q' be (complex)list;
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [POLY_EXP; COMPLEX_MUL_LZERO; COMPLEX_POW_EQ_0]),9,38,40,42;
          (?(q':(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   ((poly_exp:(complex)list->num->(complex)list)
                    (q:(complex)list)
                   ((degree:(complex)list->num) (p:(complex)list)))
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex)))
          ==> (poly:(complex)list->complex->complex) (q:(complex)list)
              (z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN ((o) MP_TAC (SPEC (parse_term "z:complex"))))),9,38,40,42,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [divides; FUN_EQ_THM; POLY_MUL]),9,38,40,42,44;
        (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
        ((degree:(complex)list->num) (p:(complex)list)))
        ==> (!(x:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)
                 ==> (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (then_ (X_GEN_TAC (parse_term "z:complex")) DISCH_TAC) (MP_TAC th))),9,38,40,41;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),9,38,40,40,45;
      ((!(x:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)
            ==> (poly:(complex)list->complex->complex)
                (q:(complex)list)
                (x:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)) /\
       (degree:(complex)list->num) (p:(complex)list) =
       (degree:(complex)list->num) (p:(complex)list) /\
       ~((degree:(complex)list->num) (p:(complex)list) = 0)
       ==> (poly_divides:(complex)list->(complex)list->bool)
           (p:(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            (q:(complex)list)
           ((degree:(complex)list->num) (p:(complex)list))))
      ==> (!(x:complex).
               (poly:(complex)list->complex->complex) (p:(complex)list)
               (x:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)
               ==> (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) =
          ((poly_divides:(complex)list->(complex)list->bool)
           (p:(complex)list)
           ((poly_exp:(complex)list->num->(complex)list)
            (q:(complex)list)
           ((degree:(complex)list->num) (p:(complex)list))) \/
           (poly:(complex)list->complex->complex) (p:(complex)list) =
           (poly:(complex)list->complex->complex) [] /\
           (poly:(complex)list->complex->complex) (q:(complex)list) =
           (poly:(complex)list->complex->complex) []) [46]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,38,39;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "degree p";
     parse_term "p:complex list";
     parse_term "q:complex list"] NULLSTELLENSATZ_LEMMA)),9,38,46;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)
         ==> (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((poly_divides:(complex)list->(complex)list->bool)
     (p:(complex)list)
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     ((degree:(complex)list->num) (p:(complex)list))) \/
     (poly:(complex)list->complex->complex) (p:(complex)list) =
     (poly:(complex)list->complex->complex) [] /\
     (poly:(complex)list->complex->complex) (q:(complex)list) =
     (poly:(complex)list->complex->complex) []) [47]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "degree p = 0")),9,10,37;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,47;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "poly p = poly []")),2,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful lemma I should have proved ages ago.                               *)
(* ------------------------------------------------------------------------- *)

let CONSTANT_DEGREE = Miz3_inline.prove
 (`!p. constant(poly p) <=> (degree p = 0)`,
  ("@binding:Complex/quelim.ml:169:4:CONSTANT_DEGREE:0", {miz|!(p:(complex)list). (constant (poly p) <=> degree p = 0)
proof
  let p be (complex)list;
  (forall w z. poly p w = poly p z) <=> degree p = 0 [sufficient]
  proof
    (forall w z. poly p w = poly p z) ==> degree p = 0 [forward]
    proof
      now [sufficient2]
        assume forall z. poly p z = poly p (Cx (&0)) [hyp];
        thus degree p = 0
        proof
          degree [poly p (Cx (&0))] = 0 [first]
          proof
            PRE
            (LENGTH
            (if poly p (Cx (&0)) = Cx (&0) then [] else [poly p (Cx (&0))])) =
            0 [sufficient3]
            proof
              now [first2]
                assume poly p (Cx (&0)) = Cx (&0) [hyp2];
                thus ((((=) :num->num->bool)
                  ((PRE :num->num) ((LENGTH :(complex)list->num) (NIL :(complex)list))))
                 ((NUMERAL :num->num) (_0 :num))) by (REWRITE_TAC [LENGTH] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp2;
              end;
              now [second]
                assume ~(poly p (Cx (&0)) = Cx (&0)) [hyp3];
                thus PRE (LENGTH [poly p (Cx (&0))]) = 0 by (REWRITE_TAC [LENGTH] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp3;
              end;
            qed by COND_CASES_TAC, hyp, first2, second;
          qed by REWRITE_TAC [degree; normalize], sufficient3;
          degree [poly p (Cx (&0))] = 0 ==> degree p = 0 [second2]
          proof
            degree [poly p (Cx (&0))] = degree p [sufficient4]
            proof
              poly [poly p (Cx (&0))] = poly p [sufficient5] by (REWRITE_TAC [FUN_EQ_THM; poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN FIRST_ASSUM ((o) ACCEPT_TAC GSYM)), hyp;
            qed by MATCH_MP_TAC DEGREE_WELLDEF, sufficient5;
          qed by MATCH_MP_TAC (ARITH_RULE (parse_term "(x = y) ==> (x = 0) ==> (y = 0)")), sufficient4;
        qed by SUBGOAL_THEN (parse_term "degree [poly p (Cx(&0))] = 0") MP_TAC, hyp, first, second2;
      end;
    qed by DISCH_THEN ((o) ((o) ASSUME_TAC GSYM) (SPEC (parse_term "Cx(&0)"))), sufficient2;
    degree p = 0 ==> (forall w z. poly p w = poly p z) [backward]
    proof
      degree p = 0
      ==> (forall w z. poly (normalize p) w = poly (normalize p) z) [sufficient6]
      proof
        PRE (LENGTH (normalize p)) = 0
        ==> (forall w z. poly (normalize p) w = poly (normalize p) z) [sufficient7]
        proof
          forall l. PRE (LENGTH l) = 0 ==> (forall w z. poly l w = poly l z) [sufficient8]
          proof
            ((((/\) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((PRE :num->num)
                   ((LENGTH :(complex)list->num) (NIL :(complex)list))))
                 ((NUMERAL :num->num) (_0 :num))))
               (((!) :(complex->bool)->bool)
                (\(w :complex).
                 (((!) :(complex->bool)->bool)
                  (\(z :complex).
                   ((((=) :complex->complex->bool)
                     (((poly :(complex)list->complex->complex)
                       (NIL :(complex)list)) (w :complex)))
                    (((poly :(complex)list->complex->complex) (NIL :(complex)list))
                     (z :complex)))))))))
             (((!) :(complex->bool)->bool)
              (\(a0 :complex).
               (((!) :((complex)list->bool)->bool)
                (\(a1 :(complex)list).
                 ((((==>) :bool->bool->bool)
                   ((((==>) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((PRE :num->num)
                        ((LENGTH :(complex)list->num) (a1 :(complex)list))))
                      ((NUMERAL :num->num) (_0 :num))))
                    (((!) :(complex->bool)->bool)
                     (\(w :complex).
                      (((!) :(complex->bool)->bool)
                       (\(z :complex).
                        ((((=) :complex->complex->bool)
                          (((poly :(complex)list->complex->complex)
                            (a1 :(complex)list)) (w :complex)))
                         (((poly :(complex)list->complex->complex)
                           (a1 :(complex)list)) (z :complex)))))))))
                  ((((==>) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((PRE :num->num)
                       ((LENGTH :(complex)list->num)
                        (((CONS :complex->(complex)list->(complex)list)
                          (a0 :complex)) (a1 :(complex)list)))))
                     ((NUMERAL :num->num) (_0 :num))))
                   (((!) :(complex->bool)->bool)
                    (\(w :complex).
                     (((!) :(complex->bool)->bool)
                      (\(z :complex).
                       ((((=) :complex->complex->bool)
                         (((poly :(complex)list->complex->complex)
                           (((CONS :complex->(complex)list->(complex)list)
                             (a0 :complex)) (a1 :(complex)list))) (w :complex)))
                        (((poly :(complex)list->complex->complex)
                          (((CONS :complex->(complex)list->(complex)list)
                            (a0 :complex)) (a1 :(complex)list))) (z :complex)))))))))))))) [sufficient9] by (REWRITE_TAC [poly] THEN SIMP_TAC [LENGTH; PRE; LENGTH_EQ_NIL; poly; COMPLEX_MUL_RZERO]);
          qed by MATCH_MP_TAC list_INDUCT, sufficient9;
        qed by SPEC_TAC ((parse_term "normalize p"), (parse_term "l:complex list")), sufficient8;
      qed by REWRITE_TAC [degree], sufficient7;
    qed by ONCE_REWRITE_TAC [GSYM POLY_NORMALIZE], sufficient6;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [constant], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* It would be nicer to prove this without using algebraic closure...        *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_DEGREE_LEMMA = Miz3_inline.prove
 (`!n p q. (degree(p) = n)
           ==> n <= degree(p ** q) \/ (poly(p ** q) = poly [])`,
  ("@binding:Complex/quelim.ml:190:4:DIVIDES_DEGREE_LEMMA:0", {miz|!(n:num) (p:(complex)list) (q:(complex)list).
    (degree:(complex)list->num) (p:(complex)list) = (n:num)
    ==> (n:num) <=
        (degree:(complex)list->num)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) \/
        (poly:(complex)list->complex->complex)
        ((poly_mul:(complex)list->(complex)list->(complex)list)
         (p:(complex)list)
        (q:(complex)list)) =
        (poly:(complex)list->complex->complex) [] [1]
proof
  !(p:(complex)list) (q:(complex)list).
      (degree:(complex)list->num) (p:(complex)list) = 0
      ==> 0 <=
          (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) \/
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) [] [2]
    by REWRITE_TAC [LE_0];
  !(n:num).
      (!(p:(complex)list) (q:(complex)list).
           (degree:(complex)list->num) (p:(complex)list) = (n:num)
           ==> (n:num) <=
               (degree:(complex)list->num)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list)) \/
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list)) =
               (poly:(complex)list->complex->complex) [])
      ==> (!(p:(complex)list) (q:(complex)list).
               (degree:(complex)list->num) (p:(complex)list) =
               (SUC:num->num) (n:num)
               ==> (SUC:num->num) (n:num) <=
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list)) \/
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex) []) [3]
  proof
    let n be num;
    assume !(p:(complex)list) (q:(complex)list).
               (degree:(complex)list->num) (p:(complex)list) = (n:num)
               ==> (n:num) <=
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list)) \/
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (p:(complex)list)
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex) [] [4];
    !(p:(complex)list) (q:(complex)list).
        (degree:(complex)list->num) (p:(complex)list) =
        (SUC:num->num) (n:num)
        ==> (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [5]
    proof
      let p q be (complex)list;
      assume (degree:(complex)list->num) (p:(complex)list) =
             (SUC:num->num) (n:num) [6];
      !(a:complex).
          (poly:(complex)list->complex->complex) (p:(complex)list)
          (a:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0)
          ==> (SUC:num->num) (n:num) <=
              (degree:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
              (q:(complex)list)) \/
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (p:(complex)list)
              (q:(complex)list)) =
              (poly:(complex)list->complex->complex) [] [7]
      proof
        let a be complex;
        (degree:(complex)list->num) [] = (SUC:num->num) (n:num)
        ==> (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list) []
            (q:(complex)list)) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list) []
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [8]
        proof
          assume (degree:(complex)list->num) [] =
                 (SUC:num->num) (n:num) [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [POLY_MUL; poly; COMPLEX_MUL_LZERO; FUN_EQ_THM]),4,9;
        !(r:(complex)list).
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            (r:(complex)list)) =
            (SUC:num->num) (n:num)
            ==> (SUC:num->num) (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (r:(complex)list))
                (q:(complex)list)) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (r:(complex)list))
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex) [] [10]
        proof
          let r be (complex)list;
          assume (degree:(complex)list->num)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 (r:(complex)list)) =
                 (SUC:num->num) (n:num) [11];
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (r:(complex)list))
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (r:(complex)list)
          (q:(complex)list))) [12]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [FUN_EQ_THM; POLY_MUL; COMPLEX_MUL_ASSOC]),4,11;
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_neg:complex->complex) (a:complex);
             (Cx:real->complex) ((real_of_num:num->real)1)]
           (r:(complex)list))
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           [(complex_neg:complex->complex) (a:complex);
            (Cx:real->complex) ((real_of_num:num->real)1)]
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (r:(complex)list)
          (q:(complex)list)))
          ==> (SUC:num->num) (n:num) <=
              (degree:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (r:(complex)list))
              (q:(complex)list)) \/
              (poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                [(complex_neg:complex->complex) (a:complex);
                 (Cx:real->complex) ((real_of_num:num->real)1)]
               (r:(complex)list))
              (q:(complex)list)) =
              (poly:(complex)list->complex->complex) [] [13]
          proof
            assume (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    (r:(complex)list))
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list))) [14];
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (r:(complex)list)
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) []
            ==> (~((poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (degree:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list))) =
                     (degree:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list)) +
                     1)
            ==> (SUC:num->num) (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) =
                (poly:(complex)list->complex->complex) [] [15]
            proof
              assume (poly:(complex)list->complex->complex)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list)) =
                     (poly:(complex)list->complex->complex) [] [16];
              (~(!(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (r:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)) =
                     (poly:(complex)list->complex->complex) []
                     (x:complex))
               ==> (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list))) =
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) +
                   1)
              ==> (SUC:num->num) (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) \/
                  (!(x:complex).
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (x:complex))
                       ((poly:(complex)list->complex->complex) []
                       (x:complex)) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [17]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [poly; COMPLEX_MUL_RZERO]),4,11,14,16;
              (~(!(x:complex).
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (r:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)) =
                     (poly:(complex)list->complex->complex) []
                     (x:complex))
               ==> (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list))) =
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) +
                   1)
              ==> (SUC:num->num) (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) \/
                  (!(x:complex).
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (x:complex))
                       ((poly:(complex)list->complex->complex)
                        ((poly_mul:(complex)list->(complex)list->(complex)list)
                         (r:(complex)list)
                        (q:(complex)list))
                       (x:complex)) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,16,17;
              (~(!(x:complex).
                     (poly:(complex)list->complex->complex)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list))
                     (x:complex) =
                     (poly:(complex)list->complex->complex) []
                     (x:complex))
               ==> (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list))) =
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) +
                   1)
              ==> (SUC:num->num) (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) \/
                  (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (r:(complex)list)
                       (q:(complex)list)))
                       (x:complex) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [POLY_MUL]),4,11,14,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,11,14,16,19;
            ~((poly:(complex)list->complex->complex)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (q:(complex)list)) =
              (poly:(complex)list->complex->complex) [])
            ==> (~((poly:(complex)list->complex->complex)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (degree:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list))) =
                     (degree:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      (r:(complex)list)
                     (q:(complex)list)) +
                     1)
            ==> (SUC:num->num) (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) =
                (poly:(complex)list->complex->complex) [] [20]
            proof
              assume ~((poly:(complex)list->complex->complex)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (r:(complex)list)
                       (q:(complex)list)) =
                       (poly:(complex)list->complex->complex) []) [21];
              (degree:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               [(complex_neg:complex->complex) (a:complex);
                (Cx:real->complex) ((real_of_num:num->real)1)]
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (q:(complex)list))) =
              (degree:(complex)list->num)
              ((poly_mul:(complex)list->(complex)list->(complex)list)
               (r:(complex)list)
              (q:(complex)list)) +
              1
              ==> (SUC:num->num) (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) \/
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) =
                  (poly:(complex)list->complex->complex) [] [22]
              proof
                assume (degree:(complex)list->num)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (r:(complex)list)
                       (q:(complex)list))) =
                       (degree:(complex)list->num)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (r:(complex)list)
                       (q:(complex)list)) +
                       1 [23];
                (poly:(complex)list->complex->complex)
                (r:(complex)list) =
                (poly:(complex)list->complex->complex) []
                ==> (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [] [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [poly; FUN_EQ_THM; POLY_MUL; COMPLEX_ENTIRE]),4,11,14,23;
                ~((poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list)) =
                  (poly:(complex)list->complex->complex) [])
                ==> ~((poly:(complex)list->complex->complex)
                      (r:(complex)list) =
                      (poly:(complex)list->complex->complex) []) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~b ==> ~a <=> a ==> b")]),4,11,14,23,24;
                ~((poly:(complex)list->complex->complex)
                  (r:(complex)list) =
                  (poly:(complex)list->complex->complex) []) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~((poly:(complex)list->complex->complex)\n  ((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n  (q:(complex)list)) =\n  (poly:(complex)list->complex->complex) [])")),4,11,14,21,23,25;
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) =
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) +
                1
                ==> ~((poly:(complex)list->complex->complex)
                      ((poly_mul:(complex)list->(complex)list->(complex)list)
                       (r:(complex)list)
                      (q:(complex)list)) =
                      (poly:(complex)list->complex->complex) [])
                ==> (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (r:(complex)list))
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)))
                ==> (degree:(complex)list->num) (r:(complex)list) + 1 =
                    (SUC:num->num) (n:num)
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [] [27]
                proof
                  assume (degree:(complex)list->num)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          (r:(complex)list)
                         (q:(complex)list))) =
                         (degree:(complex)list->num)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          (r:(complex)list)
                         (q:(complex)list)) +
                         1 [28];
                  assume ~((poly:(complex)list->complex->complex)
                           ((poly_mul:(complex)list->(complex)list->(complex)list)
                            (r:(complex)list)
                           (q:(complex)list)) =
                           (poly:(complex)list->complex->complex) []) [29];
                  assume (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          ((poly_mul:(complex)list->(complex)list->(complex)list)
                           [(complex_neg:complex->complex) (a:complex);
                            (Cx:real->complex)
                            ((real_of_num:num->real)1)]
                          (r:(complex)list))
                         (q:(complex)list)) =
                         (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          [(complex_neg:complex->complex) (a:complex);
                           (Cx:real->complex)
                           ((real_of_num:num->real)1)]
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          (r:(complex)list)
                         (q:(complex)list))) [30];
                  assume (degree:(complex)list->num) (r:(complex)list) +
                         1 =
                         (SUC:num->num) (n:num) [31];
                  (degree:(complex)list->num) (r:(complex)list) + 1 =
                  (SUC:num->num) (n:num)
                  ==> (degree:(complex)list->num) (r:(complex)list) =
                      (n:num) [32]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,30,29,28;
                  (degree:(complex)list->num) (r:(complex)list) =
                  (n:num) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "degree r + 1 = SUC n")),4,31,30,29,28,32;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,31,30,29,28,33;
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                (r:(complex)list)) =
                (degree:(complex)list->num) (r:(complex)list) + 1
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [] [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,11,14,21,23,27;
                (~((poly:(complex)list->complex->complex)
                   (r:(complex)list) =
                   (poly:(complex)list->complex->complex) [])
                 ==> (degree:(complex)list->num)
                     ((poly_mul:(complex)list->(complex)list->(complex)list)
                      [(complex_neg:complex->complex) (a:complex);
                       (Cx:real->complex) ((real_of_num:num->real)1)]
                     (r:(complex)list)) =
                     (degree:(complex)list->num) (r:(complex)list) + 1)
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) =
                    (poly:(complex)list->complex->complex) [] [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,11,14,21,23,26,34;
                (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex) [] [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "r:complex list";
     parse_term "(complex_neg:complex->complex) (a:complex)"]
     LINEAR_MUL_DEGREE)),4,11,14,21,23,35;
                (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list))) =
                    (poly:(complex)list->complex->complex) [] [37]
                proof
                  assume (n:num) <=
                         (degree:(complex)list->num)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          (r:(complex)list)
                         (q:(complex)list)) [38];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,11,14,21,23,38;
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex) []
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list))) =
                    (poly:(complex)list->complex->complex) [] [39]
                proof
                  assume (poly:(complex)list->complex->complex)
                         ((poly_mul:(complex)list->(complex)list->(complex)list)
                          (r:(complex)list)
                         (q:(complex)list)) =
                         (poly:(complex)list->complex->complex) [] [40];
                  (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list)) \/
                  (!(x:complex).
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (x:complex))
                       ((poly:(complex)list->complex->complex) []
                       (x:complex)) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [41]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [poly; COMPLEX_MUL_RZERO]),4,11,14,21,23,40;
                  (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list)) \/
                  (!(x:complex).
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       (x:complex))
                       ((poly:(complex)list->complex->complex)
                        ((poly_mul:(complex)list->(complex)list->(complex)list)
                         (r:(complex)list)
                        (q:(complex)list))
                       (x:complex)) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,21,23,40,41;
                  (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list)) \/
                  (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        [(complex_neg:complex->complex) (a:complex);
                         (Cx:real->complex) ((real_of_num:num->real)1)]
                       ((poly_mul:(complex)list->(complex)list->(complex)list)
                        (r:(complex)list)
                       (q:(complex)list)))
                       (x:complex) =
                       (poly:(complex)list->complex->complex) []
                       (x:complex)) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [POLY_MUL]),4,11,14,21,23,40,42;
                  (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list)) \/
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) =
                  (poly:(complex)list->complex->complex) [] [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,11,14,21,23,40,43;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,21,23,40,44;
                (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex) []
                ==> (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list))) =
                    (poly:(complex)list->complex->complex) [] [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_TAC),4,11,14,21,23,37,39;
                (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) =
                (poly:(complex)list->complex->complex) []
                ==> (SUC:num->num) (n:num) <=
                    (degree:(complex)list->num)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list)) +
                    1 \/
                    (poly:(complex)list->complex->complex)
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     [(complex_neg:complex->complex) (a:complex);
                      (Cx:real->complex) ((real_of_num:num->real)1)]
                    ((poly_mul:(complex)list->(complex)list->(complex)list)
                     (r:(complex)list)
                    (q:(complex)list))) =
                    (poly:(complex)list->complex->complex) [] [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC n <= m + 1 <=> n <= m")]),4,11,14,21,23,45;
                (SUC:num->num) (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list)) +
                1 \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) =
                (poly:(complex)list->complex->complex) [] [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(n:num) <=\n(degree:(complex)list->num)\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(q:(complex)list)) \\/\n(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(q:(complex)list)) =\n(poly:(complex)list->complex->complex) []")
  MP_TAC),4,11,14,21,23,36,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,21,23,47;
              (~((poly:(complex)list->complex->complex)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (r:(complex)list)
                 (q:(complex)list)) =
                 (poly:(complex)list->complex->complex) [])
               ==> (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    [(complex_neg:complex->complex) (a:complex);
                     (Cx:real->complex) ((real_of_num:num->real)1)]
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list))) =
                   (degree:(complex)list->num)
                   ((poly_mul:(complex)list->(complex)list->(complex)list)
                    (r:(complex)list)
                   (q:(complex)list)) +
                   1)
              ==> (SUC:num->num) (n:num) <=
                  (degree:(complex)list->num)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) \/
                  (poly:(complex)list->complex->complex)
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   [(complex_neg:complex->complex) (a:complex);
                    (Cx:real->complex) ((real_of_num:num->real)1)]
                  ((poly_mul:(complex)list->(complex)list->(complex)list)
                   (r:(complex)list)
                  (q:(complex)list))) =
                  (poly:(complex)list->complex->complex) [] [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,21,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),4,11,14,21,48;
            (~((poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (r:(complex)list)
               (q:(complex)list)) =
               (poly:(complex)list->complex->complex) [])
             ==> (degree:(complex)list->num)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  [(complex_neg:complex->complex) (a:complex);
                   (Cx:real->complex) ((real_of_num:num->real)1)]
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (r:(complex)list)
                 (q:(complex)list))) =
                 (degree:(complex)list->num)
                 ((poly_mul:(complex)list->(complex)list->(complex)list)
                  (r:(complex)list)
                 (q:(complex)list)) +
                 1)
            ==> (SUC:num->num) (n:num) <=
                (degree:(complex)list->num)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) \/
                (poly:(complex)list->complex->complex)
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 [(complex_neg:complex->complex) (a:complex);
                  (Cx:real->complex) ((real_of_num:num->real)1)]
                ((poly_mul:(complex)list->(complex)list->(complex)list)
                 (r:(complex)list)
                (q:(complex)list))) =
                (poly:(complex)list->complex->complex) [] [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(q:(complex)list)) =\n(poly:(complex)list->complex->complex) []")),4,11,14,15,20;
            (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (r:(complex)list)
            (q:(complex)list))) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (r:(complex)list)
            (q:(complex)list))) =
            (poly:(complex)list->complex->complex) [] [50] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term
        "(poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(q:(complex)list)";
     parse_term "(complex_neg:complex->complex) (a:complex)"]
     LINEAR_MUL_DEGREE)),4,11,14,49;
            (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (r:(complex)list)
            (q:(complex)list))) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (r:(complex)list))
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,14,50;
            (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (r:(complex)list))
            (q:(complex)list)) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_neg:complex->complex) (a:complex);
               (Cx:real->complex) ((real_of_num:num->real)1)]
             (r:(complex)list))
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP DEGREE_WELLDEF))),4,11,14,51;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,11,14,52;
        qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n ((poly_mul:(complex)list->(complex)list->(complex)list)\n  [(complex_neg:complex->complex) (a:complex);\n   (Cx:real->complex) ((real_of_num:num->real)1)]\n (r:(complex)list))\n(q:(complex)list)) =\n(poly:(complex)list->complex->complex)\n((poly_mul:(complex)list->(complex)list->(complex)list)\n [(complex_neg:complex->complex) (a:complex);\n  (Cx:real->complex) ((real_of_num:num->real)1)]\n((poly_mul:(complex)list->(complex)list->(complex)list) (r:(complex)list)\n(q:(complex)list)))")
  ASSUME_TAC),4,11,12,13;
        (?(q:(complex)list).
             (p:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list))
        ==> (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [53]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:complex list") SUBST_ALL_TAC)),4,6,10;
        (p:(complex)list) = [] \/
        (?(q:(complex)list).
             (p:(complex)list) =
             (poly_mul:(complex)list->(complex)list->(complex)list)
             [(complex_neg:complex->complex) (a:complex);
              (Cx:real->complex) ((real_of_num:num->real)1)]
             (q:(complex)list))
        ==> (SUC:num->num) (n:num) <=
            (degree:(complex)list->num)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) \/
            (poly:(complex)list->complex->complex)
            ((poly_mul:(complex)list->(complex)list->(complex)list)
             (p:(complex)list)
            (q:(complex)list)) =
            (poly:(complex)list->complex->complex) [] [54]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),4,6,8,53;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES]),4,6,54;
      (?(z:complex).
           (poly:(complex)list->complex->complex) (p:(complex)list)
           (z:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (SUC:num->num) (n:num) <=
          (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) \/
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) [] [55]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:complex") MP_TAC)),4,6,7;
      (~(constant:(complex->complex)->bool)
        ((poly:(complex)list->complex->complex) (p:(complex)list))
       ==> (?(z:complex).
                (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)))
      ==> (SUC:num->num) (n:num) <=
          (degree:(complex)list->num)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) \/
          (poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (q:(complex)list)) =
          (poly:(complex)list->complex->complex) [] [56]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CONSTANT_DEGREE; NOT_SUC]),4,6,55;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "p:complex list") FUNDAMENTAL_THEOREM_OF_ALGEBRA)),4,6,56;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_0]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let DIVIDES_DEGREE = Miz3_inline.prove
 (`!p q. p divides q ==> degree(p) <= degree(q) \/ (poly q = poly [])`,
  ("@binding:Complex/quelim.ml:228:4:DIVIDES_DEGREE:0", {miz|!(p:(complex)list) (q:(complex)list).
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list)
    ==> (degree:(complex)list->num) (p:(complex)list) <=
        (degree:(complex)list->num) (q:(complex)list) \/
        (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [] [1]
proof
  let p q be (complex)list;
  !(r:(complex)list).
      (poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (r:(complex)list))
      ==> (degree:(complex)list->num) (p:(complex)list) <=
          (degree:(complex)list->num) (q:(complex)list) \/
          (poly:(complex)list->complex->complex) (q:(complex)list) =
          (poly:(complex)list->complex->complex) [] [2]
  proof
    let r be (complex)list;
    (poly:(complex)list->complex->complex) (q:(complex)list) =
    (poly:(complex)list->complex->complex)
    ((poly_mul:(complex)list->(complex)list->(complex)list)
     (p:(complex)list)
    (r:(complex)list))
    ==> (degree:(complex)list->num) (p:(complex)list) <=
        (degree:(complex)list->num) (q:(complex)list) \/
        (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [] [3]
    proof
      assume (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (r:(complex)list)) [4];
      (degree:(complex)list->num) (p:(complex)list) <=
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (r:(complex)list)) \/
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (r:(complex)list)) =
      (poly:(complex)list->complex->complex) [] [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVIDES_DEGREE_LEMMA]),4;
      (degree:(complex)list->num) (p:(complex)list) <=
      (degree:(complex)list->num)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (r:(complex)list)) \/
      (poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex) [] [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP DEGREE_WELLDEF))),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(q':(complex)list).
      (poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q':(complex)list))
      ==> (degree:(complex)list->num) (p:(complex)list) <=
          (degree:(complex)list->num) (q:(complex)list) \/
          (poly:(complex)list->complex->complex) (q:(complex)list) =
          (poly:(complex)list->complex->complex) [] [7]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "r:complex list")),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations on multivariate polynomials.                        *)
(* ------------------------------------------------------------------------- *)

let MPOLY_BASE_CONV =
  let pth_0 = Miz3_inline.prove
   (`Cx(&0) = poly [] x`,
    ("@binding:Complex/quelim.ml:240:14:__miz3_local_12140:0", {miz|parameter x be complex;
Cx (&0) = poly [] x by REWRITE_TAC [poly];
|miz}))
  and pth_1 = Miz3_inline.prove
   (`c = poly [c] x`,
    ("@binding:Complex/quelim.ml:243:14:__miz3_local_12209:0", {miz|parameter c x be complex;
c = poly [c] x by REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
|miz}))
  and pth_var = Miz3_inline.prove
   (`x = poly [Cx(&0); Cx(&1)] x`,
    ("@binding:Complex/quelim.ml:246:16:__miz3_local_12312:0", {miz|parameter x be complex;
x = poly [Cx (&0); Cx (&1)] x by (REWRITE_TAC [poly; COMPLEX_ADD_LID; COMPLEX_MUL_RZERO] THEN REWRITE_TAC [COMPLEX_ADD_RID; COMPLEX_MUL_RID]);
|miz}))
  and zero_tm = `Cx(&0)`
  and c_tm = `c:complex`
  and x_tm = `x:complex` in
  let rec MPOLY_BASE_CONV avs tm =
    if avs = [] then REFL tm
    else if tm = zero_tm then INST [hd avs,x_tm] pth_0
    else if tm = hd avs then
      let th1 = INST [tm,x_tm] pth_var in
      let th2 =
        (LAND_CONV
          (COMB2_CONV (RAND_CONV (MPOLY_BASE_CONV (tl avs)))
                      (LAND_CONV (MPOLY_BASE_CONV (tl avs)))))
        (rand(concl th1)) in
      TRANS th1 th2
    else
      let th1 = MPOLY_BASE_CONV (tl avs) tm in
      let th2 = INST [hd avs,x_tm; rand(concl th1),c_tm] pth_1 in
      TRANS th1 th2 in
  MPOLY_BASE_CONV;;

let MPOLY_NORM_CONV =
  let pth_0 = Miz3_inline.prove
   (`poly [Cx(&0)] x = poly [] x`,
    ("@binding:Complex/quelim.ml:271:14:__miz3_local_13145:0", {miz|parameter x be complex;
poly [Cx (&0)] x = poly [] x by REWRITE_TAC [poly; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO];
|miz}))
  and pth_1 = Miz3_inline.prove
   (`poly [poly [] y] x = poly [] x`,
    ("@binding:Complex/quelim.ml:274:14:__miz3_local_13259:0", {miz|parameter y x be complex;
poly [poly [] y] x = poly [] x by REWRITE_TAC [poly; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO];
|miz})) in
  let conv_fwd = REWR_CONV(CONJUNCT2 poly)
  and conv_bck = REWR_CONV(GSYM(CONJUNCT2 poly))
  and conv_0 = GEN_REWRITE_CONV I [pth_0]
  and conv_1 = GEN_REWRITE_CONV I [pth_1] in
  let rec NORM0_CONV tm =
   (conv_0 ORELSEC
    (conv_fwd THENC RAND_CONV(RAND_CONV NORM0_CONV) THENC conv_bck THENC
     TRY_CONV NORM0_CONV)) tm
  and NORM1_CONV tm =
   (conv_1 ORELSEC
    (conv_fwd THENC RAND_CONV(RAND_CONV NORM1_CONV) THENC conv_bck THENC
     TRY_CONV NORM1_CONV)) tm in
  fun avs -> TRY_CONV(if avs = [] then NORM0_CONV else NORM1_CONV);;

let MPOLY_ADD_CONV,MPOLY_TADD_CONV =
  let add_conv0 = GEN_REWRITE_CONV I (butlast (CONJUNCTS POLY_ADD_CLAUSES))
  and add_conv1 = GEN_REWRITE_CONV I [last (CONJUNCTS POLY_ADD_CLAUSES)]
  and add_conv = REWR_CONV(GSYM POLY_ADD) in
  let rec MPOLY_ADD_CONV avs tm =
    if avs = [] then COMPLEX_RAT_ADD_CONV tm else
    (add_conv THENC LAND_CONV(MPOLY_TADD_CONV avs) THENC
     MPOLY_NORM_CONV (tl avs)) tm
  and MPOLY_TADD_CONV avs tm =
    (add_conv0 ORELSEC
      (add_conv1 THENC
       LAND_CONV (MPOLY_ADD_CONV (tl avs)) THENC
       RAND_CONV (MPOLY_TADD_CONV avs))) tm in
  MPOLY_ADD_CONV,MPOLY_TADD_CONV;;

let MPOLY_CMUL_CONV,MPOLY_TCMUL_CONV,MPOLY_MUL_CONV,MPOLY_TMUL_CONV =
  let cmul_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 poly_cmul]
    and cmul_conv1 = GEN_REWRITE_CONV I [CONJUNCT2 poly_cmul]
    and cmul_conv = REWR_CONV(GSYM POLY_CMUL)
    and mul_conv0 = GEN_REWRITE_CONV I [CONJUNCT1 POLY_MUL_CLAUSES]
    and mul_conv1 = GEN_REWRITE_CONV I [CONJUNCT1(CONJUNCT2 POLY_MUL_CLAUSES)]
    and mul_conv2 = GEN_REWRITE_CONV I [CONJUNCT2(CONJUNCT2 POLY_MUL_CLAUSES)]
    and mul_conv = REWR_CONV(GSYM POLY_MUL) in
  let rec MPOLY_CMUL_CONV avs tm =
    (cmul_conv THENC LAND_CONV(MPOLY_TCMUL_CONV avs)) tm
  and MPOLY_TCMUL_CONV avs tm =
    (cmul_conv0 ORELSEC
      (cmul_conv1 THENC
       LAND_CONV (MPOLY_MUL_CONV (tl avs)) THENC
       RAND_CONV (MPOLY_TCMUL_CONV avs))) tm
  and MPOLY_MUL_CONV avs tm =
    if avs = [] then COMPLEX_RAT_MUL_CONV tm else
    (mul_conv THENC LAND_CONV(MPOLY_TMUL_CONV avs)) tm
  and MPOLY_TMUL_CONV avs tm =
    (mul_conv0 ORELSEC
     (mul_conv1 THENC MPOLY_TCMUL_CONV avs) ORELSEC
     (mul_conv2 THENC
      COMB2_CONV (RAND_CONV(MPOLY_TCMUL_CONV avs))
                 (COMB2_CONV (RAND_CONV(MPOLY_BASE_CONV (tl avs)))
                             (MPOLY_TMUL_CONV avs)) THENC
      MPOLY_TADD_CONV avs)) tm in
  MPOLY_CMUL_CONV,MPOLY_TCMUL_CONV,MPOLY_MUL_CONV,MPOLY_TMUL_CONV;;

let MPOLY_SUB_CONV =
  let pth = Miz3_inline.prove
   (`(poly p x - poly q x) = (poly p x + Cx(--(&1)) * poly q x)`,
    ("@binding:Complex/quelim.ml:335:12:__miz3_local_15876:0", {miz|parameter p q be (complex)list;
parameter x be complex;
(complex_sub:complex->complex->complex)
((poly:(complex)list->complex->complex) (p:(complex)list) (x:complex))
((poly:(complex)list->complex->complex) (q:(complex)list) (x:complex)) =
(complex_add:complex->complex->complex)
((poly:(complex)list->complex->complex) (p:(complex)list) (x:complex))
((complex_mul:complex->complex->complex)
 ((Cx:real->complex)
 ((real_neg:real->real) ((real_of_num:num->real)1)))
((poly:(complex)list->complex->complex) (q:(complex)list) (x:complex))) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz})) in
  let APPLY_PTH_CONV = REWR_CONV pth in
  fun avs ->
     APPLY_PTH_CONV THENC
     RAND_CONV(LAND_CONV (MPOLY_BASE_CONV (tl avs)) THENC
               MPOLY_CMUL_CONV avs) THENC
     MPOLY_ADD_CONV avs;;

let MPOLY_POW_CONV =
  let cnv_0 = GEN_REWRITE_CONV I [CONJUNCT1 complex_pow]
  and cnv_1 = GEN_REWRITE_CONV I [CONJUNCT2 complex_pow] in
  let rec MPOLY_POW_CONV avs tm =
    try (cnv_0 THENC MPOLY_BASE_CONV avs) tm with Failure _ ->
    (RAND_CONV num_CONV THENC
     cnv_1 THENC (RAND_CONV (MPOLY_POW_CONV avs)) THENC
     MPOLY_MUL_CONV avs) tm in
  MPOLY_POW_CONV;;

(* ------------------------------------------------------------------------- *)
(* Recursive conversion to polynomial form.                                  *)
(* ------------------------------------------------------------------------- *)

let POLYNATE_CONV =
  let ELIM_SUB_CONV = REWR_CONV
    (SIMPLE_COMPLEX_ARITH `x - y = x + Cx(--(&1)) * y`)
  and ELIM_NEG_CONV = REWR_CONV
    (SIMPLE_COMPLEX_ARITH `--x = Cx(--(&1)) * x`)
  and ELIM_POW_0_CONV = GEN_REWRITE_CONV I [CONJUNCT1 complex_pow]
  and ELIM_POW_1_CONV =
    RAND_CONV num_CONV THENC GEN_REWRITE_CONV I [CONJUNCT2 complex_pow] in
  let rec ELIM_POW_CONV tm =
    (ELIM_POW_0_CONV ORELSEC (ELIM_POW_1_CONV THENC RAND_CONV ELIM_POW_CONV))
    tm in
  let polynet = itlist (uncurry net_of_conv)
    [`x pow n`,(fun cnv avs -> LAND_CONV (cnv avs) THENC MPOLY_POW_CONV avs);
     `x * y`,(fun cnv avs -> BINOP_CONV (cnv avs) THENC MPOLY_MUL_CONV avs);
     `x + y`,(fun cnv avs -> BINOP_CONV (cnv avs) THENC MPOLY_ADD_CONV avs);
     `x - y`,(fun cnv avs -> BINOP_CONV (cnv avs) THENC MPOLY_SUB_CONV avs);
     `--x`,(fun cnv avs -> ELIM_NEG_CONV THENC (cnv avs))]
    empty_net in
  let rec POLYNATE_CONV avs tm =
    try snd(hd(lookup tm polynet)) POLYNATE_CONV avs tm
    with Failure _ -> MPOLY_BASE_CONV avs tm in
  POLYNATE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Cancellation conversion.                                                  *)
(* ------------------------------------------------------------------------- *)

let POLY_PAD_RULE =
  let pth = Miz3_inline.prove
   (`(poly p x = Cx(&0)) ==> (poly (CONS (Cx(&0)) p) x = Cx(&0))`,
    ("@binding:Complex/quelim.ml:387:12:__miz3_local_18132:0", {miz|parameter p be (complex)list;
parameter x be complex;
poly p x = Cx (&0) ==> poly (CONS (Cx (&0)) p) x = Cx (&0) by SIMP_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
|miz})) in
  let MATCH_pth = MATCH_MP pth in
  fun avs th ->
     let th1 = MATCH_pth th in
     CONV_RULE(funpow 3 LAND_CONV (MPOLY_BASE_CONV (tl avs))) th1;;

let POLY_CANCEL_EQ_CONV =
  let pth_1 = Miz3_inline.prove
   (`(p = Cx(&0)) /\ ~(a = Cx(&0))
     ==> !q b. (q = Cx(&0)) <=> (a * q - b * p = Cx(&0))`,
    ("@binding:Complex/quelim.ml:396:14:__miz3_local_18454:0", {miz|parameter a p be complex;
(p:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
==> (!(q:complex) (b:complex).
         ((q:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) =
         (complex_sub:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (a:complex)
         (q:complex))
         ((complex_mul:complex->complex->complex) (b:complex)
         (p:complex)) =
         (Cx:real->complex) ((real_of_num:num->real)0)) [1] by SIMP_TAC [COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE];
|miz})) in
  let MATCH_CANCEL_THM = MATCH_MP pth_1 in
  let rec POLY_CANCEL_EQ_CONV avs n ath eth tm =
    let m = length(dest_list(lhand(lhand tm))) in
    if m < n then REFL tm else
    let th1 = funpow (m - n) (POLY_PAD_RULE avs) eth in
    let th2 = MATCH_CANCEL_THM (CONJ th1 ath) in
    let th3 = SPECL [lhs tm; last(dest_list(lhand(lhs tm)))] th2 in
    let th4 = CONV_RULE(RAND_CONV(LAND_CONV
                (BINOP_CONV(MPOLY_CMUL_CONV avs)))) th3 in
    let th5 = CONV_RULE(RAND_CONV(LAND_CONV (MPOLY_SUB_CONV avs))) th4 in
    TRANS th5 (POLY_CANCEL_EQ_CONV avs n ath eth (rand(concl th5))) in
  POLY_CANCEL_EQ_CONV;;

let RESOLVE_EQ_RAW =
  let pth = Miz3_inline.prove
   (`(poly [] x = Cx(&0)) /\
     (poly [c] x = c)`,
    ("@binding:Complex/quelim.ml:414:12:__miz3_local_19277:0", {miz|parameter x c be complex;
poly [] x = Cx (&0) /\ poly [c] x = c by REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
|miz})) in
  let REWRITE_pth = GEN_REWRITE_CONV LAND_CONV [pth] in
  let rec RESOLVE_EQ asm tm =
    try EQT_INTRO(find (fun th -> concl th = tm) asm) with Failure _ ->
    let tm' = mk_neg tm in
    try EQF_INTRO(find (fun th -> concl th = tm') asm) with Failure _ ->
    try let th1 = REWRITE_pth tm in
        TRANS th1 (RESOLVE_EQ asm (rand(concl th1)))
    with Failure _ -> COMPLEX_RAT_EQ_CONV tm in
  RESOLVE_EQ;;

let RESOLVE_EQ asm tm =
  let th = RESOLVE_EQ_RAW asm tm in
  try EQF_ELIM th with Failure _ -> EQT_ELIM th;;

let RESOLVE_EQ_THEN =
  let MATCH_pth = MATCH_MP
  (TAUT `(p ==> (q <=> q1)) /\ (~p ==> (q <=> q2))
         ==> (q <=> (p /\ q1 \/ ~p /\ q2))`) in
  fun asm tm yfn nfn  ->
    try let th = RESOLVE_EQ asm tm in
        if is_neg(concl th) then nfn (th::asm) th else yfn (th::asm) th
    with Failure _ ->
        let tm' = mk_neg tm in
        let yth = DISCH tm (yfn (ASSUME tm :: asm) (ASSUME tm))
        and nth = DISCH tm' (nfn (ASSUME tm' :: asm) (ASSUME tm')) in
    MATCH_pth (CONJ yth nth);;

let POLY_CANCEL_ENE_CONV avs n ath eth tm =
  if is_neg tm then RAND_CONV(POLY_CANCEL_EQ_CONV avs n ath eth) tm
  else POLY_CANCEL_EQ_CONV avs n ath eth tm;;

let RESOLVE_NE =
  let NEGATE_NEGATE_RULE = GEN_REWRITE_RULE I [TAUT `p <=> (~p <=> F)`] in
  fun asm tm ->
    try let th = RESOLVE_EQ asm (rand tm) in
        if is_neg(concl th) then EQT_INTRO th
        else NEGATE_NEGATE_RULE th
    with Failure _ -> REFL tm;;

(* ------------------------------------------------------------------------- *)
(* Conversion for division of polynomials.                                   *)
(* ------------------------------------------------------------------------- *)

let LAST_CONV = GEN_REWRITE_CONV REPEATC [LAST_CLAUSES];;

let LENGTH_CONV =
  let cnv_0 = GEN_REWRITE_CONV I [CONJUNCT1 LENGTH]
  and cnv_1 = GEN_REWRITE_CONV I [CONJUNCT2 LENGTH] in
  let rec LENGTH_CONV tm =
    try cnv_0 tm with Failure _ ->
    (cnv_1 THENC RAND_CONV LENGTH_CONV THENC NUM_SUC_CONV) tm in
  LENGTH_CONV;;

let EXPAND_EX_BETA_CONV =
  let pth = Miz3_inline.prove(`EX P [c] = P c`,("@binding:Complex/quelim.ml:472:12:__miz3_local_21455:0", {miz|parameter P be ?213405->bool;
parameter c be ?213405;
(EX:(?213405->bool)->(?213405)list->bool) (P:?213405->bool)
[(c:?213405)] <=>
(P:?213405->bool) (c:?213405) by REWRITE_TAC [EX];
|miz})) in
  let cnv_0 = GEN_REWRITE_CONV I [CONJUNCT1 EX]
  and cnv_1 = GEN_REWRITE_CONV I [pth]
  and cnv_2 = GEN_REWRITE_CONV I [CONJUNCT2 EX] in
  let rec EXPAND_EX_BETA_CONV tm =
    try (cnv_1 THENC BETA_CONV) tm with Failure _ -> try
        (cnv_2 THENC COMB2_CONV (RAND_CONV BETA_CONV)
                                EXPAND_EX_BETA_CONV) tm
    with Failure _ -> cnv_0 tm in
  EXPAND_EX_BETA_CONV;;

let POLY_DIVIDES_PAD_RULE =
  let pth = Miz3_inline.prove
   (`p divides q ==> p divides (CONS (Cx(&0)) q)`,
    ("@binding:Complex/quelim.ml:484:12:__miz3_local_21937:0", {miz|parameter p q be (complex)list;
(poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
(q:(complex)list)
==> (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((CONS:complex->(complex)list->(complex)list)
     ((Cx:real->complex) ((real_of_num:num->real)0))
    (q:(complex)list)) [1]
proof
  !(r:(complex)list).
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (r:(complex)list)
           (x:complex)))
      ==> (?(q':(complex)list).
               !(x:complex).
                   (complex_mul:complex->complex->complex) (x:complex)
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex)) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [2]
  proof
    let r be (complex)list;
    assume !(x:complex).
               (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (r:(complex)list)
               (x:complex)) [3];
    !(x:complex).
        (complex_mul:complex->complex->complex) (x:complex)
        ((complex_mul:complex->complex->complex)
         ((poly:(complex)list->complex->complex) (p:(complex)list)
         (x:complex))
        ((poly:(complex)list->complex->complex) (r:(complex)list)
        (x:complex))) =
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (r:(complex)list)
        (x:complex))) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_MUL_AC]),3;
    !(x:complex).
        (complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex)) =
        (complex_mul:complex->complex->complex)
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))
        ((poly:(complex)list->complex->complex)
         ((poly_mul:(complex)list->(complex)list->(complex)list)
          [(Cx:real->complex) ((real_of_num:num->real)0);
           (Cx:real->complex) ((real_of_num:num->real)1)]
         (r:(complex)list))
        (x:complex)) [5] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [poly;
  COMPLEX_MUL_RZERO;
  COMPLEX_ADD_LID;
  COMPLEX_ADD_RID;
  COMPLEX_MUL_RID;
  POLY_MUL]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list)\n[(Cx:real->complex) ((real_of_num:num->real)0);\n (Cx:real->complex) ((real_of_num:num->real)1)]\n(r:(complex)list)")),3,5;
  (?(q':(complex)list).
       !(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (q':(complex)list)
           (x:complex)))
  ==> (?(q':(complex)list).
           !(x:complex).
               (complex_mul:complex->complex->complex) (x:complex)
               ((poly:(complex)list->complex->complex)
                (q:(complex)list)
               (x:complex)) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (q':(complex)list)
               (x:complex))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:complex list") ASSUME_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divides; FUN_EQ_THM; POLY_MUL; poly; COMPLEX_ADD_LID]),6;
|miz})) in
  let APPLY_pth = MATCH_MP pth in
  fun avs n tm ->
    funpow n
     (CONV_RULE(RAND_CONV(LAND_CONV(MPOLY_BASE_CONV (tl avs)))) o APPLY_pth)
     (SPEC tm POLY_DIVIDES_REFL);;

let POLY_DIVIDES_PAD_CONST_RULE =
  let pth = Miz3_inline.prove
   (`p divides q ==> !a. p divides (a ## q)`,
    ("@binding:Complex/quelim.ml:499:12:__miz3_local_22567:0", {miz|parameter p q be (complex)list;
(poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
(q:(complex)list)
==> (!(a:complex).
         (poly_divides:(complex)list->(complex)list->bool)
         (p:(complex)list)
         ((poly_cmul:complex->(complex)list->(complex)list) (a:complex)
         (q:(complex)list))) [1]
proof
  !(r:(complex)list).
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (r:(complex)list)
           (x:complex)))
      ==> (!(a:complex).
               ?(q':(complex)list).
                   !(x:complex).
                       (complex_mul:complex->complex->complex)
                       (a:complex)
                       ((poly:(complex)list->complex->complex)
                        (q:(complex)list)
                       (x:complex)) =
                       (complex_mul:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (x:complex))
                       ((poly:(complex)list->complex->complex)
                        (q':(complex)list)
                       (x:complex))) [2]
  proof
    let r be (complex)list;
    assume !(x:complex).
               (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (r:(complex)list)
               (x:complex)) [3];
    !(a:complex).
        ?(q':(complex)list).
            !(x:complex).
                (complex_mul:complex->complex->complex) (a:complex)
                ((poly:(complex)list->complex->complex)
                 (q:(complex)list)
                (x:complex)) =
                (complex_mul:complex->complex->complex)
                ((poly:(complex)list->complex->complex)
                 (p:(complex)list)
                (x:complex))
                ((poly:(complex)list->complex->complex)
                 (q':(complex)list)
                (x:complex)) [4]
    proof
      let a be complex;
      !(x:complex).
          (complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (r:(complex)list)
          (x:complex))) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (x:complex)
           ((Cx:real->complex) ((real_of_num:num->real)0))))
          ((poly:(complex)list->complex->complex) (r:(complex)list)
          (x:complex))) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),3;
      !(x:complex).
          (complex_mul:complex->complex->complex) (a:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (x:complex)) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(a:complex)]
           (r:(complex)list))
          (x:complex)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [POLY_MUL; poly]),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list) [(a:complex)]\n(r:(complex)list)")),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:complex")),3,4;
  (?(q':(complex)list).
       !(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (q':(complex)list)
           (x:complex)))
  ==> (!(a:complex).
           ?(q':(complex)list).
               !(x:complex).
                   (complex_mul:complex->complex->complex) (a:complex)
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex)) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:complex list") ASSUME_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; divides; POLY_CMUL; POLY_MUL]),7;
|miz})) in
  let APPLY_pth = MATCH_MP pth in
  fun avs n a tm ->
    let th1 = POLY_DIVIDES_PAD_RULE avs n tm in
    let th2 = SPEC a (APPLY_pth th1) in
    CONV_RULE(RAND_CONV(MPOLY_TCMUL_CONV avs)) th2;;

let EXPAND_EX_BETA_RESOLVE_CONV asm tm =
  let th1 = EXPAND_EX_BETA_CONV tm in
  let djs = disjuncts(rand(concl th1)) in
  let th2 = end_itlist MK_DISJ (map (RESOLVE_NE asm) djs) in
  TRANS th1 th2;;

let POLY_DIVIDES_CONV =
  let pth_0 = Miz3_inline.prove
   (`LENGTH q < LENGTH p
     ==> ~(LAST p = Cx(&0))
         ==> (p divides q <=> ~(EX (\c. ~(c = Cx(&0))) q))`,
    ("@binding:Complex/quelim.ml:518:14:__miz3_local_23308:0", {miz|parameter p q be (complex)list;
(LENGTH:(complex)list->num) (q:(complex)list) <
(LENGTH:(complex)list->num) (p:(complex)list)
==> ~((LAST:(complex)list->complex) (p:(complex)list) =
      (Cx:real->complex) ((real_of_num:num->real)0))
==> (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) =
    ~(EX:(complex->bool)->(complex)list->bool)
     (\(c:complex).
          ~((c:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))
     (q:(complex)list) [1]
proof
  ~((LAST:(complex)list->complex) (p:(complex)list) =
    (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (LENGTH:(complex)list->num) (q:(complex)list) <
      (LENGTH:(complex)list->num) (p:(complex)list)
  ==> (poly_divides:(complex)list->(complex)list->bool)
      (p:(complex)list)
      (q:(complex)list) =
      ~(EX:(complex->bool)->(complex)list->bool)
       (\(c:complex).
            ~((c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)))
       (q:(complex)list) [2]
  proof
    assume ~((LAST:(complex)list->complex) (p:(complex)list) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [3];
    assume (LENGTH:(complex)list->num) (q:(complex)list) <
           (LENGTH:(complex)list->num) (p:(complex)list) [4];
    ~((poly:(complex)list->complex->complex) (q:(complex)list) =
      (poly:(complex)list->complex->complex) [])
    ==> ~((degree:(complex)list->num) (p:(complex)list) <=
          (degree:(complex)list->num) (q:(complex)list)) [5]
    proof
      assume ~((poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex) []) [6];
      ~((LENGTH:(complex)list->num) (q:(complex)list) = 0) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH_EQ_NIL]),4,3,6;
      (LENGTH:(complex)list->num)
      ((normalize:(complex)list->(complex)list) (q:(complex)list)) <=
      (LENGTH:(complex)list->num) (q:(complex)list) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH_NORMALIZE_LE]),4,3,6;
      (PRE:num->num)
      ((LENGTH:(complex)list->num)
      ((normalize:(complex)list->(complex)list) (q:(complex)list))) <=
      (LENGTH:(complex)list->num) (q:(complex)list) - 1 [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "m <= n ==> PRE m <= n - 1"))),4,3,6,8;
      ~((LENGTH:(complex)list->num) (q:(complex)list) = 0) /\
      (PRE:num->num)
      ((LENGTH:(complex)list->num)
      ((normalize:(complex)list->(complex)list) (q:(complex)list))) <=
      (LENGTH:(complex)list->num) (q:(complex)list) - 1 [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,6,7,9;
      (PRE:num->num)
      ((LENGTH:(complex)list->num)
      ((normalize:(complex)list->(complex)list) (q:(complex)list))) <
      (LENGTH:(complex)list->num) (p:(complex)list) - 1 [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "lq < lp ==> ~(lq = 0) /\\ dq <= lq - 1 ==> dq < lp - 1"))))),4,3,6,10;
      (degree:(complex)list->num) (q:(complex)list) <
      (LENGTH:(complex)list->num) (p:(complex)list) - 1 [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [degree]),4,3,6,11;
      (degree:(complex)list->num) (q:(complex)list) <
      (degree:(complex)list->num) (p:(complex)list) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NORMAL_DEGREE]),4,3,6,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_LE]),4,3,6,13;
    (degree:(complex)list->num) (p:(complex)list) <=
    (degree:(complex)list->num) (q:(complex)list) \/
    (poly:(complex)list->complex->complex) (q:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [] [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~b ==> ~a) ==> (a \\/ b ==> b)"))),4,3,5;
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list)
    ==> (poly:(complex)list->complex->complex) (q:(complex)list) =
        (poly:(complex)list->complex->complex) [] [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_DEGREE))),4,3,14;
    (!(x:complex).
         (poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex) =
         (poly:(complex)list->complex->complex) [] (x:complex))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex) [] (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [16]
    proof
      assume !(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (poly:(complex)list->complex->complex) [] (x:complex) [17];
      !(x:complex).
          (poly:(complex)list->complex->complex) [] (x:complex) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((poly:(complex)list->complex->complex) [] (x:complex)) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [poly; COMPLEX_MUL_RZERO]),4,3,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "[]:complex list")),4,3,17,18;
    (poly:(complex)list->complex->complex) (q:(complex)list) =
    (poly:(complex)list->complex->complex) []
    ==> (poly_divides:(complex)list->(complex)list->bool)
        (p:(complex)list)
        (q:(complex)list) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [divides; POLY_MUL; FUN_EQ_THM]),4,3,16;
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) =
    (poly:(complex)list->complex->complex) (q:(complex)list) =
    (poly:(complex)list->complex->complex) [] [20]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,15,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_EX; GSYM POLY_ZERO]),4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})) in
  let APPLY_pth0 = PART_MATCH (lhand o rand o rand) pth_0 in
  let pth_1 = Miz3_inline.prove
   (`~(a = Cx(&0))
     ==> p divides p'
         ==> (!x. a * poly q x - poly p' x = poly r x)
             ==> (p divides q <=> p divides r)`,
    ("@binding:Complex/quelim.ml:537:14:__miz3_local_24261:0", {miz|parameter a be complex;
parameter p' q p r be (complex)list;
~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
==> (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (p':(complex)list)
==> (!(x:complex).
         (complex_sub:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (a:complex)
         ((poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex)))
         ((poly:(complex)list->complex->complex) (p':(complex)list)
         (x:complex)) =
         (poly:(complex)list->complex->complex) (r:(complex)list)
         (x:complex))
==> (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (q:(complex)list) =
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (r:(complex)list) [1]
proof
  assume ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [2];
  !(t:(complex)list).
      (poly:(complex)list->complex->complex) (p':(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (t:(complex)list))
      ==> (!(x:complex).
               (complex_sub:complex->complex->complex)
               ((complex_mul:complex->complex->complex) (a:complex)
               ((poly:(complex)list->complex->complex)
                (q:(complex)list)
               (x:complex)))
               ((poly:(complex)list->complex->complex)
                (p':(complex)list)
               (x:complex)) =
               (poly:(complex)list->complex->complex) (r:(complex)list)
               (x:complex))
      ==> (?(q':(complex)list).
               (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q':(complex)list))) =
          (?(q:(complex)list).
               (poly:(complex)list->complex->complex) (r:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list))) [3]
  proof
    let t be (complex)list;
    !(s:(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (?(q':(complex)list).
                 !(x:complex).
                     (complex_sub:complex->complex->complex)
                     ((complex_mul:complex->complex->complex)
                      (a:complex)
                     ((poly:(complex)list->complex->complex)
                      (q:(complex)list)
                     (x:complex)))
                     ((complex_mul:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     (x:complex))) =
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [4]
    proof
      let s be (complex)list;
      !(x:complex).
          (complex_sub:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex))))
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex))) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (a:complex)
           ((poly:(complex)list->complex->complex) (s:(complex)list)
           (x:complex)))
          ((complex_mul:complex->complex->complex)
           ((complex_neg:complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1)))
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex)))) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMPLE_COMPLEX_ARITH_TAC),2;
      !(x:complex).
          (complex_sub:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (x:complex))))
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex))) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
          ((poly:(complex)list->complex->complex)
           ((poly_add:(complex)list->(complex)list->(complex)list)
            ((poly_cmul:complex->(complex)list->(complex)list)
             (a:complex)
            (s:(complex)list))
           ((poly_cmul:complex->(complex)list->(complex)list)
            ((complex_neg:complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1)))
           (t:(complex)list)))
          (x:complex)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL; POLY_ADD; POLY_CMUL]),2,5;
      ?(q':(complex)list).
          !(x:complex).
              (complex_sub:complex->complex->complex)
              ((complex_mul:complex->complex->complex) (a:complex)
              ((complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (x:complex))))
              ((complex_mul:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))
              ((poly:(complex)list->complex->complex) (t:(complex)list)
              (x:complex))) =
              (complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex))
              ((poly:(complex)list->complex->complex)
               (q':(complex)list)
              (x:complex)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(poly_add:(complex)list->(complex)list->(complex)list)\n((poly_cmul:complex->(complex)list->(complex)list) (a:complex)\n(s:(complex)list))\n((poly_cmul:complex->(complex)list->(complex)list)\n ((complex_neg:complex->complex)\n ((Cx:real->complex) ((real_of_num:num->real)1)))\n(t:(complex)list))")),2,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),2,7;
    (?(q':(complex)list).
         !(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex)))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (complex_sub:complex->complex->complex)
                 ((complex_mul:complex->complex->complex) (a:complex)
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex)))
                 ((complex_mul:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex))) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") MP_TAC)),2,4;
    !(s:(complex)list).
        (!(x:complex).
             (complex_sub:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (a:complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)))
             ((complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex))) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (s:(complex)list)
             (x:complex)))
        ==> (?(q':(complex)list).
                 !(x:complex).
                     (poly:(complex)list->complex->complex)
                     (q:(complex)list)
                     (x:complex) =
                     (complex_mul:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (x:complex))
                     ((poly:(complex)list->complex->complex)
                      (q':(complex)list)
                     (x:complex))) [9]
    proof
      let s be (complex)list;
      (!(x:complex).
           (complex_sub:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (a:complex)
           ((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex)))
           ((complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex))
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex))) =
           (complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex))
           ((poly:(complex)list->complex->complex) (s:(complex)list)
           (x:complex)))
      ==> (?(q':(complex)list).
               !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (q:(complex)list)
                   (x:complex) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (q':(complex)list)
                   (x:complex))) [10]
      proof
        assume !(x:complex).
                   (complex_sub:complex->complex->complex)
                   ((complex_mul:complex->complex->complex) (a:complex)
                   ((poly:(complex)list->complex->complex)
                    (q:(complex)list)
                   (x:complex)))
                   ((complex_mul:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (x:complex))) =
                   (complex_mul:complex->complex->complex)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (s:(complex)list)
                   (x:complex)) [11];
        !(z:complex).
            (poly:(complex)list->complex->complex) (q:(complex)list)
            (z:complex) =
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex))
            ((poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_inv:complex->complex) (a:complex)]
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (t:(complex)list)
             (s:(complex)list)))
            (z:complex)) [12]
        proof
          let z be complex;
          (complex_sub:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (a:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex)))
          ((complex_mul:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (z:complex))
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (z:complex))) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (z:complex))
          ==> (complex_mul:complex->complex->complex) (a:complex)
              ((poly:(complex)list->complex->complex) (q:(complex)list)
              (z:complex)) =
              (complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (z:complex))
              ((poly:(complex)list->complex->complex) (s:(complex)list)
              (z:complex)))
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex)) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),2,11;
          (complex_mul:complex->complex->complex) (a:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex)) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (z:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (z:complex)))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex)) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "z:complex")))),2,11,13;
          (complex_mul:complex->complex->complex)
          ((complex_inv:complex->complex) (a:complex))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex))) =
          (complex_mul:complex->complex->complex)
          ((complex_inv:complex->complex) (a:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))
           ((poly:(complex)list->complex->complex) (s:(complex)list)
           (z:complex)))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex)))
          ==> (poly:(complex)list->complex->complex) (q:(complex)list)
              (z:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_inv:complex->complex) (a:complex))
              ((complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (z:complex))
               ((poly:(complex)list->complex->complex)
                (s:(complex)list)
               (z:complex)))
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex))) [15]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]),2,11;
          (complex_mul:complex->complex->complex) (a:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex)) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (z:complex))
          ((poly:(complex)list->complex->complex) (s:(complex)list)
          (z:complex)))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex))
          ==> (poly:(complex)list->complex->complex) (q:(complex)list)
              (z:complex) =
              (complex_mul:complex->complex->complex)
              ((complex_inv:complex->complex) (a:complex))
              ((complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (z:complex))
               ((poly:(complex)list->complex->complex)
                (s:(complex)list)
               (z:complex)))
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex))) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (AP_TERM
        (parse_term
           "(complex_mul:complex->complex->complex)\n((complex_inv:complex->complex) (a:complex))")))),2,11,15;
          (poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex) =
          (complex_mul:complex->complex->complex)
          ((complex_inv:complex->complex) (a:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))
           ((poly:(complex)list->complex->complex) (s:(complex)list)
           (z:complex)))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex))) [17] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(complex_mul:complex->complex->complex) (a:complex)\n((poly:(complex)list->complex->complex) (q:(complex)list) (z:complex)) =\n(complex_mul:complex->complex->complex)\n((complex_add:complex->complex->complex)\n ((poly:(complex)list->complex->complex) (t:(complex)list) (z:complex))\n((poly:(complex)list->complex->complex) (s:(complex)list) (z:complex)))\n((poly:(complex)list->complex->complex) (p:(complex)list) (z:complex))")
  MP_TAC),2,11,14,16;
          (poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex)
           [(complex_inv:complex->complex) (a:complex)]
          (z:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))
           ((poly:(complex)list->complex->complex) (s:(complex)list)
           (z:complex)))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex))) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),2,11,17;
          (poly:(complex)list->complex->complex) (q:(complex)list)
          (z:complex) =
          (complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex)
           ((poly_mul:(complex)list->(complex)list->(complex)list)
            [(complex_inv:complex->complex) (a:complex)]
           ((poly_add:(complex)list->(complex)list->(complex)list)
            (t:(complex)list)
           (s:(complex)list)))
          (z:complex))
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_MUL; POLY_ADD; GSYM COMPLEX_MUL_ASSOC]),2,11,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM]),2,11,19;
        !(x:complex).
            (poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex) =
            (complex_mul:complex->complex->complex)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (x:complex))
            ((poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              [(complex_inv:complex->complex) (a:complex)]
             ((poly_add:(complex)list->(complex)list->(complex)list)
              (t:(complex)list)
             (s:(complex)list)))
            (x:complex)) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),2,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(poly_mul:(complex)list->(complex)list->(complex)list)\n[(complex_inv:complex->complex) (a:complex)]\n((poly_add:(complex)list->(complex)list->(complex)list) (t:(complex)list)\n(s:(complex)list))")),2,11,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_MUL]),2,10;
    (?(q':(complex)list).
         !(x:complex).
             (complex_sub:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (a:complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)))
             ((complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex))) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex)))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:complex list") MP_TAC)),2,9;
    (?(q':(complex)list).
         !(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex))) =
    (?(q':(complex)list).
         !(x:complex).
             (complex_sub:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (a:complex)
             ((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex)))
             ((complex_mul:complex->complex->complex)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex))) =
             (complex_mul:complex->complex->complex)
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
             ((poly:(complex)list->complex->complex) (q':(complex)list)
             (x:complex))) [22]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,8,21;
    (!(x:complex).
         (complex_sub:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (a:complex)
         ((poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex)))
         ((complex_mul:complex->complex->complex)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (x:complex))
         ((poly:(complex)list->complex->complex) (t:(complex)list)
         (x:complex))) =
         (poly:(complex)list->complex->complex) (r:(complex)list)
         (x:complex))
    ==> (?(q':(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (q:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q':(complex)list)
                 (x:complex))) =
        (?(q:(complex)list).
             !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (r:(complex)list)
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 (x:complex))) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),2,22;
    (!(x:complex).
         (complex_sub:complex->complex->complex)
         ((complex_mul:complex->complex->complex) (a:complex)
         ((poly:(complex)list->complex->complex) (q:(complex)list)
         (x:complex)))
         ((poly:(complex)list->complex->complex)
          ((poly_mul:(complex)list->(complex)list->(complex)list)
           (p:(complex)list)
          (t:(complex)list))
         (x:complex)) =
         (poly:(complex)list->complex->complex) (r:(complex)list)
         (x:complex))
    ==> (?(q':(complex)list).
             (poly:(complex)list->complex->complex) (q:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q':(complex)list))) =
        (?(q:(complex)list).
             (poly:(complex)list->complex->complex) (r:(complex)list) =
             (poly:(complex)list->complex->complex)
             ((poly_mul:(complex)list->(complex)list->(complex)list)
              (p:(complex)list)
             (q:(complex)list))) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; POLY_MUL]),2,23;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),2,24;
  !(q':(complex)list).
      (poly:(complex)list->complex->complex) (p':(complex)list) =
      (poly:(complex)list->complex->complex)
      ((poly_mul:(complex)list->(complex)list->(complex)list)
       (p:(complex)list)
      (q':(complex)list))
      ==> (!(x:complex).
               (complex_sub:complex->complex->complex)
               ((complex_mul:complex->complex->complex) (a:complex)
               ((poly:(complex)list->complex->complex)
                (q:(complex)list)
               (x:complex)))
               ((poly:(complex)list->complex->complex)
                (p':(complex)list)
               (x:complex)) =
               (poly:(complex)list->complex->complex) (r:(complex)list)
               (x:complex))
      ==> (?(q':(complex)list).
               (poly:(complex)list->complex->complex) (q:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q':(complex)list))) =
          (?(q:(complex)list).
               (poly:(complex)list->complex->complex) (r:(complex)list) =
               (poly:(complex)list->complex->complex)
               ((poly_mul:(complex)list->(complex)list->(complex)list)
                (p:(complex)list)
               (q:(complex)list))) [25]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:complex list")),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM]),2,25;
|miz})) in
  let MATCH_pth1 = MATCH_MP pth_1 in
  let rec DIVIDE_STEP_CONV avs sfn n tm =
    let m = length(dest_list(rand tm)) in
    if m < n then REFL tm else
    let th1 = POLY_DIVIDES_PAD_CONST_RULE avs (m - n)
                 (last(dest_list(rand tm))) (lhand tm) in
    let th2 = MATCH_MP (sfn tm) th1 in
    let av,bod = dest_forall(lhand(concl th2)) in
    let tm1 = vsubst [hd avs,av] (lhand bod) in
    let th3 = (LAND_CONV (MPOLY_CMUL_CONV avs) THENC MPOLY_SUB_CONV avs) tm1 in
    let th4 = MATCH_MP th2 (GEN (hd avs) th3) in
    TRANS th4 (DIVIDE_STEP_CONV avs sfn n (rand(concl th4))) in
  let zero_tm = `Cx(&0)` in
  fun asm avs tm ->
    let ath = RESOLVE_EQ asm (mk_eq(last(dest_list(lhand tm)),zero_tm)) in
    let sfn = PART_MATCH (lhand o rand o rand) (MATCH_pth1 ath)
    and n = length(dest_list(lhand tm)) in
    let th1 = DIVIDE_STEP_CONV avs sfn n tm in
    let th2 = APPLY_pth0 (rand(concl th1)) in
    let th3 = (BINOP_CONV LENGTH_CONV THENC NUM_LT_CONV) (lhand(concl th2)) in
    let th4 = MP th2 (EQT_ELIM th3) in
    let th5 = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV LAST_CONV))) th4 in
    let th6 = TRANS th1 (MP th5 ath) in
    CONV_RULE(RAND_CONV(RAND_CONV(EXPAND_EX_BETA_RESOLVE_CONV asm))) th6;;

(* ------------------------------------------------------------------------- *)
(* Apply basic Nullstellensatz principle.                                    *)
(* ------------------------------------------------------------------------- *)

let BASIC_QUELIM_CONV =
  let pth_1 = Miz3_inline.prove
   (`((?x. (poly p x = Cx(&0)) /\ ~(poly [] x = Cx(&0))) <=> F) /\
     ((?x. ~(poly [] x = Cx(&0))) <=> F) /\
     ((?x. ~(poly [c] x = Cx(&0))) <=> ~(c = Cx(&0))) /\
     ((?x. (poly [] x = Cx(&0))) <=> T) /\
     ((?x. (poly [c] x = Cx(&0))) <=> (c = Cx(&0)))`,
    ("@binding:Complex/quelim.ml:593:14:__miz3_local_27045:0", {miz|parameter p be (complex)list;
parameter c be complex;
((exists x. poly p x = Cx (&0) /\ ~(poly [] x = Cx (&0))) <=> false) /\
((exists x. ~(poly [] x = Cx (&0))) <=> false) /\
((exists x. ~(poly [c] x = Cx (&0))) <=> ~(c = Cx (&0))) /\
((exists x. poly [] x = Cx (&0)) <=> true) /\
((exists x. poly [c] x = Cx (&0)) <=> c = Cx (&0)) by REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
|miz})) in
  let APPLY_pth1 = GEN_REWRITE_CONV I [pth_1] in
  let pth_2 = Miz3_inline.prove
   (`~(LAST(CONS a (CONS b p)) = Cx(&0))
     ==> ((?x. poly (CONS a (CONS b p)) x = Cx(&0)) <=> T)`,
    ("@binding:Complex/quelim.ml:601:14:__miz3_local_27441:0", {miz|parameter a b be complex;
parameter p be (complex)list;
~((LAST:(complex)list->complex)
  ((CONS:complex->(complex)list->(complex)list) (a:complex)
  ((CONS:complex->(complex)list->(complex)list) (b:complex)
  (p:(complex)list))) =
  (Cx:real->complex) ((real_of_num:num->real)0))
==> (?(x:complex).
         (poly:(complex)list->complex->complex)
         ((CONS:complex->(complex)list->(complex)list) (a:complex)
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)))
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0)) =
    (T:bool) [1]
proof
  assume ~((LAST:(complex)list->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           ((CONS:complex->(complex)list->(complex)list) (b:complex)
           (p:(complex)list))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [2];
  !(l:(complex)list) (a':complex).
      (CONS:complex->(complex)list->(complex)list) (b:complex)
      (p:(complex)list) =
      (l:(complex)list)
      ==> (a:complex) = (a':complex)
      ==> (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (l:(complex)list)
      ==> ~((a':complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (F:bool) [3]
  proof
    let l be (complex)list;
    let a' be complex;
    assume (CONS:complex->(complex)list->(complex)list) (b:complex)
           (p:(complex)list) =
           (l:(complex)list) [4];
    assume (a:complex) = (a':complex) [5];
    assume (ALL:(complex->bool)->(complex)list->bool)
           (\(b:complex).
                (b:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           (l:(complex)list) [6];
    assume ~((a':complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [7];
    ((((==>) :bool->bool->bool)
    (((ALL :(complex->bool)->(complex)list->bool)
    (\(c :complex).
    ((((=) :complex->complex->bool) (c :complex))
    ((Cx :real->complex)
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
    (((CONS :complex->(complex)list->(complex)list) (b :complex))
    (NIL :(complex)list))))
    ((((=) :complex->complex->bool)
    ((((COND :bool->complex->complex->complex)
    ((((=) :(complex)list->(complex)list->bool) (NIL :(complex)list))
    (NIL :(complex)list))) (b :complex))
    ((LAST :(complex)list->complex) (NIL :(complex)list))))
    ((Cx :real->complex)
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL; NOT_CONS_NIL]),7,6,5,4;
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    [(b:complex)]
    ==> (LAST:(complex)list->complex) [(b:complex)] =
        (Cx:real->complex) ((real_of_num:num->real)0) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LAST]),7,6,5,4,8;
    !(h:complex) (t:(complex)list).
        ((ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (t:(complex)list))
         ==> (LAST:(complex)list->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(c:complex).
                 (c:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)))
        ==> (LAST:(complex)list->complex)
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))) =
            (Cx:real->complex) ((real_of_num:num->real)0) [10]
    proof
      let h be complex;
      let t be (complex)list;
      assume (ALL:(complex->bool)->(complex)list->bool)
             (\(c:complex).
             (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list))
             ==> (LAST:(complex)list->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0) [11];
      (ALL:(complex->bool)->(complex)list->bool)
      (\(c:complex).
           (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list)
      ==> (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (LAST:(complex)list->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0) [12]
      proof
        assume (ALL:(complex->bool)->(complex)list->bool)
               (\(c:complex).
                    (c:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0))
               (t:(complex)list) [13];
        assume (h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [14];
        assume (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [15];
        (t:(complex)list) = []
        ==> ((ALL:(complex->bool)->(complex)list->bool)
             (\(c:complex).
                  (c:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list))
             ==> (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (if (T:bool)
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [16]
        proof
          assume (t:(complex)list) = [] [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL]),7,6,5,4,15,14,13,17;
        ~((t:(complex)list) = [])
        ==> ((ALL:(complex->bool)->(complex)list->bool)
             (\(c:complex).
                  (c:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list))
             ==> (LAST:(complex)list->complex) (t:(complex)list) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (if (F:bool)
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [18]
        proof
          assume ~((t:(complex)list) = []) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL]),7,6,5,4,15,14,13,19;
        ((ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (t:(complex)list))
         ==> (if (t:(complex)list) = []
              then (b:complex)
              else (LAST:(complex)list->complex) (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (if (t:(complex)list) = []
             then (h:complex)
             else (LAST:(complex)list->complex) (t:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,5,4,15,14,13,16,18;
        ((ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (t:(complex)list))
         ==> (LAST:(complex)list->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (LAST:(complex)list->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LAST]),7,6,5,4,15,14,13,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),7,6,5,4,11,15,14,13,21;
      (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (ALL:(complex->bool)->(complex)list->bool)
      (\(c:complex).
           (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list)
      ==> (LAST:(complex)list->complex)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,11,12;
      (ALL:(complex->bool)->(complex)list->bool)
      (\(c:complex).
           (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ((CONS:complex->(complex)list->(complex)list) (b:complex)
      ((CONS:complex->(complex)list->(complex)list) (h:complex)
      (t:(complex)list)))
      ==> (if (CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list) =
              []
           then (b:complex)
           else (LAST:(complex)list->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))) =
          (Cx:real->complex) ((real_of_num:num->real)0) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; NOT_CONS_NIL]),7,6,5,4,11,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LAST]),7,6,5,4,11,23;
    !(p:(complex)list).
        (ALL:(complex->bool)->(complex)list->bool)
        (\(c:complex).
             (c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ((CONS:complex->(complex)list->(complex)list) (b:complex)
        (p:(complex)list))
        ==> (LAST:(complex)list->complex)
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            (p:(complex)list)) =
            (Cx:real->complex) ((real_of_num:num->real)0) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),7,6,5,4,9,10;
    (ALL:(complex->bool)->(complex)list->bool)
    (\(c:complex).
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ((CONS:complex->(complex)list->(complex)list) (b:complex)
    (p:(complex)list))
    ==> (LAST:(complex)list->complex)
        ((CONS:complex->(complex)list->(complex)list) (b:complex)
        (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "p:complex list"), (parse_term "p:complex list"))),7,6,5,4,24;
    ~((LAST:(complex)list->complex)
      ((CONS:complex->(complex)list->(complex)list) (b:complex)
      (p:(complex)list)) =
      (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),7,6,5,4,25;
    ~((if (CONS:complex->(complex)list->(complex)list) (b:complex)
          (p:(complex)list) =
          []
       then (a:complex)
       else (LAST:(complex)list->complex)
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            (p:(complex)list))) =
      (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL]),7,6,5,4,26;
    ~((LAST:(complex)list->complex)
      ((CONS:complex->(complex)list->(complex)list) (a:complex)
      ((CONS:complex->(complex)list->(complex)list) (b:complex)
      (p:(complex)list))) =
      (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(ALL:(complex->bool)->(complex)list->bool)
         (\(c:complex).
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LAST]),7,6,5,4,27;
    ~(ALL:(complex->bool)->(complex)list->bool)
     (\(c:complex).
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
     ((CONS:complex->(complex)list->(complex)list) (b:complex)
     (p:(complex)list)) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(LAST (CONS a (CONS b p)) = Cx (&0))")),2,7,6,5,4,28;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(ALL (\\c. c = Cx(&0)) (CONS b p))")
  (fun th -> then_ (MP_TAC th) (ASM_REWRITE_TAC []))),2,7,6,5,4,29;
  !(a':complex) (l:(complex)list).
      ~(~((a':complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (ALL:(complex->bool)->(complex)list->bool)
        (\(b:complex).
             (b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (l:(complex)list) /\
        (a:complex) = (a':complex) /\
        (CONS:complex->(complex)list->(complex)list) (b:complex)
        (p:(complex)list) =
        (l:(complex)list)) [30]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,3;
  ~(?(a':complex) (l:(complex)list).
        ~((a':complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (ALL:(complex->bool)->(complex)list->bool)
        (\(b:complex).
             (b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (l:(complex)list) /\
        (CONS:complex->(complex)list->(complex)list) (a:complex)
        ((CONS:complex->(complex)list->(complex)list) (b:complex)
        (p:(complex)list)) =
        (CONS:complex->(complex)list->(complex)list) (a':complex)
        (l:(complex)list)) [31]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_EXISTS_THM; CONS_11]),2,30;
  (~(?(a':complex) (l:(complex)list).
         ~((a':complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (ALL:(complex->bool)->(complex)list->bool)
         (\(b:complex).
              (b:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         (l:(complex)list) /\
         (CONS:complex->(complex)list->(complex)list) (a:complex)
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)) =
         (CONS:complex->(complex)list->(complex)list) (a':complex)
         (l:(complex)list))
   ==> (?(z:complex).
            (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (a:complex)
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            (p:(complex)list)))
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))
  ==> (?(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           ((CONS:complex->(complex)list->(complex)list) (b:complex)
           (p:(complex)list)))
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [32]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN MATCH_MP_TAC),2,31;
  (~(?(a':complex) (l:(complex)list).
         ~((a':complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (ALL:(complex->bool)->(complex)list->bool)
         (\(b:complex).
              (b:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         (l:(complex)list) /\
         (CONS:complex->(complex)list->(complex)list) (a:complex)
         ((CONS:complex->(complex)list->(complex)list) (b:complex)
         (p:(complex)list)) =
         (CONS:complex->(complex)list->(complex)list) (a':complex)
         (l:(complex)list))
   ==> (?(z:complex).
            (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (a:complex)
            ((CONS:complex->(complex)list->(complex)list) (b:complex)
            (p:(complex)list)))
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))
  ==> (?(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           ((CONS:complex->(complex)list->(complex)list) (b:complex)
           (p:(complex)list)))
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) =
      (T:bool) [33] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),2,32;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC (parse_term "CONS (a:complex) (CONS b p)")
     FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT)),2,33;
|miz})) in
  let APPLY_pth2 = PART_MATCH (lhand o rand) pth_2 in
  let pth_2b = Miz3_inline.prove
   (`(?x. ~(poly p x = Cx(&0))) <=> EX (\c. ~(c = Cx(&0))) p`,
    ("@binding:Complex/quelim.ml:621:15:__miz3_local_28442:0", {miz|parameter p be (complex)list;
(exists x. ~(poly p x = Cx (&0))) <=> EX (\c. ~(c = Cx (&0))) p
proof
  ~(forall x. poly p x = Cx (&0)) <=> EX (\c. ~(c = Cx (&0))) p [sufficient] by (ONCE_REWRITE_TAC [TAUT (parse_term "(~a <=> b) <=> (a <=> ~b)")] THEN REWRITE_TAC [NOT_EX; GSYM POLY_ZERO; poly; FUN_EQ_THM]);
qed by REWRITE_TAC [GSYM NOT_FORALL_THM], sufficient;
|miz})) in
  let APPLY_pth2b = GEN_REWRITE_CONV I [pth_2b] in
  let pth_3 = Miz3_inline.prove
   (`~(LAST(CONS a p) = Cx(&0))
     ==> ((?x. (poly (CONS a p) x = Cx(&0)) /\ ~(poly q x = Cx(&0))) <=>
          ~((CONS a p) divides (q exp (LENGTH p))))`,
    ("@binding:Complex/quelim.ml:627:14:__miz3_local_28740:0", {miz|parameter a be complex;
parameter q p be (complex)list;
~((LAST:(complex)list->complex)
  ((CONS:complex->(complex)list->(complex)list) (a:complex)
  (p:(complex)list)) =
  (Cx:real->complex) ((real_of_num:num->real)0))
==> (?(x:complex).
         (poly:(complex)list->complex->complex)
         ((CONS:complex->(complex)list->(complex)list) (a:complex)
         (p:(complex)list))
         (x:complex) =
         (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0))) =
    ~(poly_divides:(complex)list->(complex)list->bool)
     ((CONS:complex->(complex)list->(complex)list) (a:complex)
     (p:(complex)list))
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     ((LENGTH:(complex)list->num) (p:(complex)list))) [1]
proof
  assume ~((LAST:(complex)list->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           (p:(complex)list)) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [2];
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :complex->complex->bool)
       ((((COND :bool->complex->complex->complex)
          ((((=) :(complex)list->(complex)list->bool)
            (NIL :(complex)list)) (NIL :(complex)list))) (a :complex))
        ((LAST :(complex)list->complex) (NIL :(complex)list))))
      ((Cx :real->complex)
       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
   (((~) :bool->bool)
    (((ALL :(complex->bool)->(complex)list->bool)
      (\(c :complex).
       ((((=) :complex->complex->bool) (c :complex))
        ((Cx :real->complex)
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
     (((CONS :complex->(complex)list->(complex)list) (a :complex))
      (NIL :(complex)list))))) [3]
    from REWRITE_TAC [LAST; ALL; NOT_CONS_NIL];
  !(h:complex) (t:(complex)list).
      (~((if (t:(complex)list) = []
          then (a:complex)
          else (LAST:(complex)list->complex) (t:(complex)list)) =
         (Cx:real->complex) ((real_of_num:num->real)0))
       ==> ~(ALL:(complex->bool)->(complex)list->bool)
            (\(c:complex).
                 (c:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            ((CONS:complex->(complex)list->(complex)list) (a:complex)
            (t:(complex)list)))
      ==> ~((if (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                (t:(complex)list) =
                []
             then (a:complex)
             else (LAST:(complex)list->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> ~(ALL:(complex->bool)->(complex)list->bool)
           (\(c:complex).
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list))) [4]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~((if (t:(complex)list) = []
              then (a:complex)
              else (LAST:(complex)list->complex) (t:(complex)list)) =
             (Cx:real->complex) ((real_of_num:num->real)0))
           ==> ~(ALL:(complex->bool)->(complex)list->bool)
                (\(c:complex).
                     (c:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                ((CONS:complex->(complex)list->(complex)list)
                 (a:complex)
                (t:(complex)list)) [5];
    (t:(complex)list) = []
    ==> (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
         ==> ~(ALL:(complex->bool)->(complex)list->bool)
              (\(c:complex).
                   (c:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              ((CONS:complex->(complex)list->(complex)list) (a:complex)
              (t:(complex)list)))
    ==> ~((if (T:bool)
           then (h:complex)
           else (LAST:(complex)list->complex) (t:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [6]
    proof
      assume (t:(complex)list) = [] [7];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ALL]),7;
    ~((t:(complex)list) = [])
    ==> (~((LAST:(complex)list->complex) (t:(complex)list) =
           (Cx:real->complex) ((real_of_num:num->real)0))
         ==> ~(ALL:(complex->bool)->(complex)list->bool)
              (\(c:complex).
                   (c:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              ((CONS:complex->(complex)list->(complex)list) (a:complex)
              (t:(complex)list)))
    ==> ~((if (F:bool)
           then (h:complex)
           else (LAST:(complex)list->complex) (t:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [8]
    proof
      assume ~((t:(complex)list) = []) [9];
      (~((LAST:(complex)list->complex) (t:(complex)list) =
         (Cx:real->complex) ((real_of_num:num->real)0))
       ==> ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) /\
             (ALL:(complex->bool)->(complex)list->bool)
             (\(c:complex).
                  (c:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
             (t:(complex)list)))
      ==> ~((LAST:(complex)list->complex) (t:(complex)list) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
            (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
            (ALL:(complex->bool)->(complex)list->bool)
            (\(c:complex).
                 (c:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list)) [10]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ALL]),9,10;
    (~((if (t:(complex)list) = []
        then (a:complex)
        else (LAST:(complex)list->complex) (t:(complex)list)) =
       (Cx:real->complex) ((real_of_num:num->real)0))
     ==> ~(ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          ((CONS:complex->(complex)list->(complex)list) (a:complex)
          (t:(complex)list)))
    ==> ~((if (t:(complex)list) = []
           then (h:complex)
           else (LAST:(complex)list->complex) (t:(complex)list)) =
          (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [11]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),6,8;
    ~((if (t:(complex)list) = []
       then (h:complex)
       else (LAST:(complex)list->complex) (t:(complex)list)) =
      (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(c:complex).
               (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LAST; ALL; NOT_CONS_NIL]),5,12;
  !(p:(complex)list).
      ~((if (p:(complex)list) = []
         then (a:complex)
         else (LAST:(complex)list->complex) (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0))
      ==> ~(ALL:(complex->bool)->(complex)list->bool)
           (\(c:complex).
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           (p:(complex)list)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !(p:(complex)list).
      ~((LAST:(complex)list->complex)
        ((CONS:complex->(complex)list->(complex)list) (a:complex)
        (p:(complex)list)) =
        (Cx:real->complex) ((real_of_num:num->real)0))
      ==> ~(ALL:(complex->bool)->(complex)list->bool)
           (\(c:complex).
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           (p:(complex)list)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LAST]),13;
  ~((LAST:(complex)list->complex)
    ((CONS:complex->(complex)list->(complex)list) (a:complex)
    (p:(complex)list)) =
    (Cx:real->complex) ((real_of_num:num->real)0))
  ==> ~(ALL:(complex->bool)->(complex)list->bool)
       (\(c:complex).
            (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
       ((CONS:complex->(complex)list->(complex)list) (a:complex)
       (p:(complex)list)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:complex list"), (parse_term "p:complex list"))),14;
  ~(ALL:(complex->bool)->(complex)list->bool)
   (\(c:complex).
        (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list)) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,15;
  ~((poly:(complex)list->complex->complex)
    ((CONS:complex->(complex)list->(complex)list) (a:complex)
    (p:(complex)list)) =
    (poly:(complex)list->complex->complex) []) [17]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [POLY_ZERO]),2,16;
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (a:complex)
       (p:(complex)list))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)
       ==> (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) =
  ((poly_divides:(complex)list->(complex)list->bool)
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list))
   ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
   ((LENGTH:(complex)list->num) (p:(complex)list))) \/
   (poly:(complex)list->complex->complex)
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list)) =
   (poly:(complex)list->complex->complex) [] /\
   (poly:(complex)list->complex->complex) (q:(complex)list) =
   (poly:(complex)list->complex->complex) [])
  ==> (?(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           (p:(complex)list))
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0) /\
           ~((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))) =
      ~(poly_divides:(complex)list->(complex)list->bool)
       ((CONS:complex->(complex)list->(complex)list) (a:complex)
       (p:(complex)list))
       ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
       ((LENGTH:(complex)list->num) (p:(complex)list))) [18] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "~(poly (CONS a p) = poly [])")
  (fun th -> then_ (REWRITE_TAC [th]) (MESON_TAC []))),2,17;
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (a:complex)
       (p:(complex)list))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)
       ==> (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) =
  ((poly_divides:(complex)list->(complex)list->bool)
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list))
   ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
   ((degree:(complex)list->num)
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list)))) \/
   (poly:(complex)list->complex->complex)
   ((CONS:complex->(complex)list->(complex)list) (a:complex)
   (p:(complex)list)) =
   (poly:(complex)list->complex->complex) [] /\
   (poly:(complex)list->complex->complex) (q:(complex)list) =
   (poly:(complex)list->complex->complex) [])
  ==> (?(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (a:complex)
           (p:(complex)list))
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0) /\
           ~((poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))) =
      ~(poly_divides:(complex)list->(complex)list->bool)
       ((CONS:complex->(complex)list->(complex)list) (a:complex)
       (p:(complex)list))
       ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
       ((LENGTH:(complex)list->num) (p:(complex)list))) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [degree; NORMALIZE_EQ; LENGTH; PRE]),2,18;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "CONS (a:complex) p"; parse_term "q:complex list"]
     NULLSTELLENSATZ_UNIVARIATE)),2,19;
|miz})) in
  let APPLY_pth3 = PART_MATCH (lhand o rand) pth_3 in
  let POLY_EXP_DIVIDES_CONV =
    let pth_4 = Miz3_inline.prove
     (`(!x. (poly (q exp n) x = poly r x))
       ==> (p divides (q exp n) <=> p divides r)`,
      ("@binding:Complex/quelim.ml:645:16:__miz3_local_29591:0", {miz|parameter q p r be (complex)list;
parameter n be num;
(!(x:complex).
     (poly:(complex)list->complex->complex)
     ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
     (n:num))
     (x:complex) =
     (poly:(complex)list->complex->complex) (r:(complex)list)
     (x:complex))
==> (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    ((poly_exp:(complex)list->num->(complex)list) (q:(complex)list)
    (n:num)) =
    (poly_divides:(complex)list->(complex)list->bool) (p:(complex)list)
    (r:(complex)list) [1] by SIMP_TAC [divides; POLY_EXP; FUN_EQ_THM];
|miz})) in
    let APPLY_pth4 = MATCH_MP pth_4
    and poly_tm = `poly`
    and REWR_POLY_EXP_CONV = REWR_CONV POLY_EXP in
    let POLY_EXP_DIVIDES_CONV avs tm =
      let tm1 = mk_comb(mk_comb(poly_tm,rand tm),hd avs) in
      let th1 = REWR_POLY_EXP_CONV tm1 in
      let th2 = TRANS th1 (MPOLY_POW_CONV avs (rand(concl th1))) in
      PART_MATCH lhand (APPLY_pth4 (GEN (hd avs) th2)) tm in
    POLY_EXP_DIVIDES_CONV in
  fun asm avs tm ->
    try APPLY_pth1 tm with Failure _ ->
    try let th1 = APPLY_pth2 tm in
        let th2 = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV LAST_CONV))) th1 in
        let th3 = try MATCH_MP th2 (RESOLVE_EQ asm (rand(lhand(concl th2))))
                  with Failure _ -> failwith "Sanity failure (2a)" in
        th3
    with Failure _ -> try
        let th1 = APPLY_pth2b tm in
        TRANS th1 (EXPAND_EX_BETA_RESOLVE_CONV asm (rand(concl th1)))
    with Failure _ ->
        let th1 = APPLY_pth3 tm in
        let th2 = CONV_RULE(LAND_CONV(RAND_CONV(LAND_CONV LAST_CONV))) th1 in
        let th3 = try MATCH_MP th2 (RESOLVE_EQ asm (rand(lhand(concl th2))))
                  with Failure _ -> failwith "Sanity failure (2b)" in
        let th4 = CONV_RULE (funpow 4 RAND_CONV LENGTH_CONV) th3 in
        let th5 =
           CONV_RULE(RAND_CONV(RAND_CONV(POLY_EXP_DIVIDES_CONV avs))) th4 in
        CONV_RULE(RAND_CONV(RAND_CONV(POLY_DIVIDES_CONV asm avs))) th5;;

(* ------------------------------------------------------------------------- *)
(* Put into canonical form by multiplying inequalities.                      *)
(* ------------------------------------------------------------------------- *)

let POLY_NE_MULT_CONV =
  let pth = Miz3_inline.prove
   (`~(poly p x = Cx(&0)) /\ ~(poly q x = Cx(&0)) <=>
     ~(poly p x * poly q x = Cx(&0))`,
    ("@binding:Complex/quelim.ml:683:12:__miz3_local_31412:0", {miz|parameter p q be (complex)list;
parameter x be complex;
(~((poly:(complex)list->complex->complex) (p:(complex)list) (x:complex) =
   (Cx:real->complex) ((real_of_num:num->real)0)) /\
 ~((poly:(complex)list->complex->complex) (q:(complex)list) (x:complex) =
   (Cx:real->complex) ((real_of_num:num->real)0))) =
~((complex_mul:complex->complex->complex)
  ((poly:(complex)list->complex->complex) (p:(complex)list)
  (x:complex))
  ((poly:(complex)list->complex->complex) (q:(complex)list)
  (x:complex)) =
  (Cx:real->complex) ((real_of_num:num->real)0)) [1] by REWRITE_TAC [COMPLEX_ENTIRE; DE_MORGAN_THM];
|miz})) in
  let APPLY_pth = REWR_CONV pth in
  let rec POLY_NE_MULT_CONV avs tm =
    if not(is_conj tm) then REFL tm else
    let l,r = dest_conj tm in
    let th1 = MK_COMB(AP_TERM (rator(rator tm)) (POLY_NE_MULT_CONV avs l),
                      POLY_NE_MULT_CONV avs r) in
    let th2 = TRANS th1 (APPLY_pth (rand(concl th1))) in
    CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV(MPOLY_MUL_CONV avs)))) th2 in
  POLY_NE_MULT_CONV;;

let CORE_QUELIM_CONV =
  let CONJ_AC_RULE = AC CONJ_ACI in
  let CORE_QUELIM_CONV asm avs tm =
    let ev,bod = dest_exists tm in
    let cjs = conjuncts bod in
    let eqs,neqs = partition is_eq cjs in
    if eqs = [] then
      let th1 = MK_EXISTS ev (POLY_NE_MULT_CONV avs bod) in
      TRANS th1 (BASIC_QUELIM_CONV asm avs (rand(concl th1)))
    else if length eqs > 1 then failwith "CORE_QUELIM_CONV: Sanity failure"
    else if neqs = [] then BASIC_QUELIM_CONV asm avs tm else
    let tm1 = mk_conj(hd eqs,list_mk_conj neqs) in
    let th1 = CONJ_AC_RULE(mk_eq(bod,tm1)) in
    let th2 = CONV_RULE(funpow 2 RAND_CONV(POLY_NE_MULT_CONV avs)) th1 in
    let th3 = MK_EXISTS ev th2 in
    TRANS th3 (BASIC_QUELIM_CONV asm avs (rand(concl th3))) in
  CORE_QUELIM_CONV;;

(* ------------------------------------------------------------------------- *)
(* Main elimination coversion (for a single quantifier).                     *)
(* ------------------------------------------------------------------------- *)

let RESOLVE_EQ_NE =
  let DNE_RULE = GEN_REWRITE_RULE I
   [TAUT `((p <=> T) <=> (~p <=> F)) /\ ((p <=> F) <=> (~p <=> T))`] in
  fun asm tm ->
    if is_neg tm then DNE_RULE(RESOLVE_EQ_RAW asm (rand tm))
    else RESOLVE_EQ_RAW asm tm;;

let COMPLEX_QUELIM_CONV =
  let pth_0 = Miz3_inline.prove
   (`((poly [] x = Cx(&0)) <=> T) /\
     ((poly [] x = Cx(&0)) /\ p <=> p)`,
    ("@binding:Complex/quelim.ml:727:14:__miz3_local_33277:0", {miz|parameter x be complex;
parameter p be bool;
(poly [] x = Cx (&0) <=> true) /\ (poly [] x = Cx (&0) /\ p <=> p) by REWRITE_TAC [poly];
|miz}))
  and pth_1 = Miz3_inline.prove
   (`(~(poly [] x = Cx(&0)) <=> F) /\
     (~(poly [] x = Cx(&0)) /\ p <=> F)`,
    ("@binding:Complex/quelim.ml:731:14:__miz3_local_33398:0", {miz|parameter x be complex;
parameter p be bool;
(~(poly [] x = Cx (&0)) <=> false) /\
(~(poly [] x = Cx (&0)) /\ p <=> false) by REWRITE_TAC [poly];
|miz}))
  and pth_2 = Miz3_inline.prove
   (`(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`,
    ("@binding:Complex/quelim.ml:735:14:__miz3_local_33521:0", {miz|parameter q p r be bool;
(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r) by CONV_TAC TAUT;
|miz}))
  and zero_tm = `Cx(&0)`
  and true_tm = `T` in
  let ELIM_ZERO_RULE = GEN_REWRITE_RULE RAND_CONV [pth_0]
  and ELIM_NONZERO_RULE = GEN_REWRITE_RULE RAND_CONV [pth_1]
  and INCORP_ASSUM_THM = MATCH_MP pth_2
  and CONJ_AC_RULE = AC CONJ_ACI in
  let POLY_CONST_CONV =
    let pth = Miz3_inline.prove
     (`((poly [c] x = y) <=> (c = y)) /\
       (~(poly [c] x = y) <=> ~(c = y))`,
      ("@binding:Complex/quelim.ml:745:14:__miz3_local_33876:0", {miz|parameter x c y be complex;
(poly [c] x = y <=> c = y) /\ (~(poly [c] x = y) <=> ~(c = y)) by REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
|miz})) in
    TRY_CONV(GEN_REWRITE_CONV I [pth]) in
  let EXISTS_TRIV_CONV = REWR_CONV EXISTS_SIMP
  and EXISTS_PUSH_CONV = REWR_CONV RIGHT_EXISTS_AND_THM
  and AND_SIMP_CONV = GEN_REWRITE_CONV DEPTH_CONV
    [TAUT `(p /\ F <=> F) /\ (p /\ T <=> p) /\
           (F /\ p <=> F) /\ (T /\ p <=> p)`]
  and RESOLVE_OR_CONST_CONV asm tm =
    try RESOLVE_EQ_NE asm tm with Failure _ -> POLY_CONST_CONV tm
  and false_tm = `F` in
  let rec COMPLEX_QUELIM_CONV asm avs tm =
    let ev,bod = dest_exists tm in
    let cjs = conjuncts bod in
    let cjs_set = setify cjs in
    if length cjs_set < length cjs then
      let th1 = CONJ_AC_RULE(mk_eq(bod,list_mk_conj cjs_set)) in
      let th2 = MK_EXISTS ev th1 in
      TRANS th2 (COMPLEX_QUELIM_CONV asm avs (rand(concl th2)))
    else
    let eqs,neqs = partition is_eq cjs in
    let lens = map (length o dest_list o lhand o lhs) eqs
    and nens = map (length o dest_list o lhand o lhs o rand) neqs in
    try let zeq = el (index 0 lens) eqs in
        if cjs = [zeq] then BASIC_QUELIM_CONV asm avs tm else
        let cjs' = zeq::(subtract cjs [zeq]) in
        let th1 = ELIM_ZERO_RULE(CONJ_AC_RULE(mk_eq(bod,list_mk_conj cjs'))) in
        let th2 = MK_EXISTS ev th1 in
        TRANS th2 (COMPLEX_QUELIM_CONV asm avs (rand(concl th2)))
    with Failure _ -> try
        let zne = el (index 0 nens) neqs in
        if cjs = [zne] then BASIC_QUELIM_CONV asm avs tm else
        let cjs' = zne::(subtract cjs [zne]) in
        let th1 = ELIM_NONZERO_RULE
          (CONJ_AC_RULE(mk_eq(bod,list_mk_conj cjs'))) in
        CONV_RULE (RAND_CONV EXISTS_TRIV_CONV) (MK_EXISTS ev th1)
    with Failure _ -> try
        let ones = map snd (filter (fun (n,_) -> n = 1)
                                   (zip lens eqs @ zip nens neqs)) in
        if ones = [] then failwith "" else
        let cjs' = subtract cjs ones in
        if cjs' = [] then
          let th1 = MK_EXISTS ev (SUBS_CONV(map POLY_CONST_CONV cjs) bod) in
          TRANS th1 (EXISTS_TRIV_CONV (rand(concl th1)))
        else
          let tha = SUBS_CONV (map (RESOLVE_OR_CONST_CONV asm) ones)
                              (list_mk_conj ones) in
          let thb = CONV_RULE (RAND_CONV AND_SIMP_CONV) tha in
          if rand(concl thb) = false_tm then
            let thc = MK_CONJ thb (REFL(list_mk_conj cjs')) in
            let thd = CONV_RULE(RAND_CONV AND_SIMP_CONV) thc in
            let the = CONJ_AC_RULE(mk_eq(bod,lhand(concl thd))) in
            let thf = MK_EXISTS ev (TRANS the thd) in
            CONV_RULE(RAND_CONV EXISTS_TRIV_CONV) thf
          else
            let thc = MK_CONJ thb (REFL(list_mk_conj cjs')) in
            let thd = CONJ_AC_RULE(mk_eq(bod,lhand(concl thc))) in
            let the =  MK_EXISTS ev (TRANS thd thc) in
            let th4 = TRANS  the(EXISTS_PUSH_CONV(rand(concl the))) in
            let tm4 = rand(concl th4) in
            let th5 = COMPLEX_QUELIM_CONV asm avs (rand tm4) in
            TRANS th4 (AP_TERM (rator tm4) th5)
    with Failure _ ->
    if eqs = [] ||
       (length eqs = 1 &&
        (let ceq = mk_eq(last(dest_list(lhand(lhs(hd eqs)))),zero_tm) in
         try concl(RESOLVE_EQ asm ceq) = mk_neg ceq with Failure _ -> false) &&
        (let h = hd lens in forall (fun n -> n < h) nens))
    then
      CORE_QUELIM_CONV asm avs tm
    else
      let n = end_itlist min lens in
      let eq = el (index n lens) eqs in
      let pol = lhand(lhand eq) in
      let atm = last(dest_list pol) in
      let zeq = mk_eq(atm,zero_tm) in
      RESOLVE_EQ_THEN asm zeq
       (fun asm' yth ->
          let th0 = TRANS yth (MPOLY_BASE_CONV (tl avs) zero_tm) in
          let th1 =
            GEN_REWRITE_CONV
             (LAND_CONV o LAND_CONV o funpow (n - 1) RAND_CONV o LAND_CONV)
             [th0] eq in
          let th2 = LAND_CONV(MPOLY_NORM_CONV avs) (rand(concl th1)) in
          let th3 = MK_EXISTS ev (SUBS_CONV[TRANS th1 th2] bod) in
          TRANS th3 (COMPLEX_QUELIM_CONV asm' avs (rand(concl th3))))
       (fun asm' nth ->
          let oth = subtract cjs [eq] in
          if oth = [] then COMPLEX_QUELIM_CONV asm' avs tm else
          let eth = ASSUME eq in
          let ths = map (POLY_CANCEL_ENE_CONV avs n nth eth) oth in
          let th1 = DISCH eq (end_itlist MK_CONJ ths) in
          let th2 = INCORP_ASSUM_THM th1 in
          let th3 = TRANS (CONJ_AC_RULE(mk_eq(bod,lhand(concl th2)))) th2 in
          let th4 = MK_EXISTS ev th3 in
          TRANS th4 (COMPLEX_QUELIM_CONV asm' avs (rand(concl th4)))) in
  fun asm avs -> time(COMPLEX_QUELIM_CONV asm avs);;

(* ------------------------------------------------------------------------- *)
(* NNF conversion doing "conditionals" ~(p /\ q \/ ~p /\ r) intelligently.   *)
(* ------------------------------------------------------------------------- *)

let NNF_COND_CONV =
  let NOT_EXISTS_UNIQUE_THM = Miz3_inline.prove
   (`~(?!x. P x) <=> (!x. ~P x) \/ ?x x'. P x /\ P x' /\ ~(x = x')`,
    ("@binding:Complex/quelim.ml:850:30:__miz3_local_38876:0", {miz|parameter P be ?214205->bool;
~(existsunique x. P x) <=>
(forall x. ~P x) \/ (exists x x'. P x /\ P x' /\ ~(x = x')) by REWRITE_TAC [EXISTS_UNIQUE_THM; DE_MORGAN_THM; NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; CONJ_ASSOC];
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
     TAUT `~(p <=> q) <=> (p /\ ~q) \/ (~p /\ q)`;
     TAUT `(p <=> q) <=> (p /\ q) \/ (~p /\ ~q)`;
     TAUT `~(p /\ q \/ ~p /\ r) <=> p /\ ~q \/ ~p /\ ~r`] in
  GEN_REWRITE_CONV TOP_SWEEP_CONV tauts;;

(* ------------------------------------------------------------------------- *)
(* Overall procedure for multiple quantifiers in any first order formula.    *)
(* ------------------------------------------------------------------------- *)

let FULL_COMPLEX_QUELIM_CONV =
  let ELIM_FORALL_CONV =
    let pth = Miz3_inline.prove(`(!x. P x) <=> ~(?x. ~(P x))`,("@binding:Complex/quelim.ml:875:14:__miz3_local_39869:0", {miz|parameter P be ?214306->bool;
(forall (x:?214306). (P:?214306->bool) (x:?214306)) <=>
~(exists (x:?214306). ~(P:?214306->bool) (x:?214306)) by MESON_TAC [];
|miz})) in
    REWR_CONV pth in
  let ELIM_EQ_CONV =
    let pth = SIMPLE_COMPLEX_ARITH `(x = y) <=> (x - y = Cx(&0))`
    and zero_tm = `Cx(&0)` in
    let REWR_pth = REWR_CONV pth in
    fun avs tm ->
      if rand tm = zero_tm then LAND_CONV(POLYNATE_CONV avs) tm
      else (REWR_pth THENC LAND_CONV(POLYNATE_CONV avs)) tm in
  let SIMP_DNF_CONV =
    GEN_REWRITE_CONV TOP_DEPTH_CONV (basic_rewrites()) THENC
    NNF_COND_CONV THENC DNF_CONV in
  let DISTRIB_EXISTS_CONV = GEN_REWRITE_CONV I [EXISTS_OR_THM] in
  let TRIV_EXISTS_CONV = GEN_REWRITE_CONV I [EXISTS_SIMP] in
  let complex_ty = `:complex` in
  let FINAL_SIMP_CONV =
    GEN_REWRITE_CONV DEPTH_CONV [CX_INJ] THENC
    REAL_RAT_REDUCE_CONV THENC
    GEN_REWRITE_CONV TOP_DEPTH_CONV (basic_rewrites()) in
  let rec FULL_COMPLEX_QUELIM_CONV avs tm =
     if is_forall tm then
        let th1 = ELIM_FORALL_CONV tm in
        let th2 = FULL_COMPLEX_QUELIM_CONV avs (rand(concl th1)) in
        TRANS th1 th2
     else if is_neg tm then
        AP_TERM (rator tm) (FULL_COMPLEX_QUELIM_CONV avs (rand tm))
     else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
        let lop,r = dest_comb tm in
        let op,l = dest_comb lop in
        let thl = FULL_COMPLEX_QUELIM_CONV avs l
        and thr = FULL_COMPLEX_QUELIM_CONV avs r in
        MK_COMB(AP_TERM(rator(rator tm)) thl,thr)
     else if is_exists tm then
        let ev,bod = dest_exists tm in
        let th0 = FULL_COMPLEX_QUELIM_CONV (ev::avs) bod in
        let th1 = MK_EXISTS ev (CONV_RULE(RAND_CONV SIMP_DNF_CONV) th0) in
        TRANS th1 (DISTRIB_AND_COMPLEX_QUELIM_CONV (ev::avs) (rand(concl th1)))
     else if is_eq tm then
        ELIM_EQ_CONV avs tm
     else failwith "unexpected type of formula"
  and DISTRIB_AND_COMPLEX_QUELIM_CONV avs tm =
    try TRIV_EXISTS_CONV tm
    with Failure _ -> try
        (DISTRIB_EXISTS_CONV THENC
         BINOP_CONV (DISTRIB_AND_COMPLEX_QUELIM_CONV avs)) tm
    with Failure _ -> COMPLEX_QUELIM_CONV [] avs tm in
  fun tm ->
        let avs = filter (fun t -> type_of t = complex_ty) (frees tm) in
        (FULL_COMPLEX_QUELIM_CONV avs THENC FINAL_SIMP_CONV) tm;;
