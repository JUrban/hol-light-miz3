(* ========================================================================= *)
(* #64: L'Hopital's rule.                                                    *)
(* ========================================================================= *)

needs "Library/analysis.ml";;

override_interface ("-->",`(tends_real_real)`);;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Cauchy mean value theorem.                                                *)
(* ------------------------------------------------------------------------- *)

let MVT2 = Miz3_inline.prove
 (`!f g a b.
        a < b /\
        (!x. a <= x /\ x <= b ==> f contl x /\ g contl x) /\
        (!x. a < x /\ x < b ==> f differentiable x /\ g differentiable x)
        ==> ?z f' g'. a < z /\ z < b /\ (f diffl f') z /\ (g diffl g') z /\
                      (f b - f a) * g' = (g b - g a) * f'`,
  ("@binding:100/lhopital.ml:15:4:MVT2:0", {miz|!(f:real->real) (g:real->real) (a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real) /\
    (!(x:real).
         (real_le:real->real->bool) (a:real) (x:real) /\
         (real_le:real->real->bool) (x:real) (b:real)
         ==> (f:real->real) contl (x:real) /\
             (g:real->real) contl (x:real)) /\
    (!(x:real).
         (real_lt:real->real->bool) (a:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (b:real)
         ==> (f:real->real) differentiable (x:real) /\
             (g:real->real) differentiable (x:real))
    ==> (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (b:real))
             ((f:real->real) (a:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (b:real))
             ((g:real->real) (a:real)))
             (f':real)) [1]
proof
  !(f:real->real) (g:real->real) (b:real) (a:real).
      (!(x:real).
           (real_lt:real->real->bool) (a:real) (x:real) /\
           (real_lt:real->real->bool) (x:real) (b:real)
           ==> (f:real->real) differentiable (x:real) /\
               (g:real->real) differentiable (x:real))
      ==> (!(x:real).
               (real_le:real->real->bool) (a:real) (x:real) /\
               (real_le:real->real->bool) (x:real) (b:real)
               ==> (f:real->real) contl (x:real) /\
                   (g:real->real) contl (x:real))
      ==> (real_lt:real->real->bool) (a:real) (b:real)
      ==> (?(z:real) (f':real) (g':real).
               (real_lt:real->real->bool) (a:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (b:real) /\
               ((f:real->real) diffl (f':real)) (z:real) /\
               ((g:real->real) diffl (g':real)) (z:real) /\
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))
               (g':real) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real)))
               (f':real)) [2]
  proof
    let f g be real->real;
    let b a be real;
    assume !(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real)
               ==> (f:real->real) differentiable (x:real) /\
                   (g:real->real) differentiable (x:real) [3];
    assume !(x:real).
               (real_le:real->real->bool) (a:real) (x:real) /\
               (real_le:real->real->bool) (x:real) (b:real)
               ==> (f:real->real) contl (x:real) /\
                   (g:real->real) contl (x:real) [4];
    assume (real_lt:real->real->bool) (a:real) (b:real) [5];
    !(x:real).
        (real_lt:real->real->bool) (a:real) (x:real) /\
        (real_lt:real->real->bool) (x:real) (b:real)
        ==> (\(x:real).
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real) ((f:real->real) (x:real))
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real))))
                 ((real_mul:real->real->real) ((g:real->real) (x:real))
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real))))) differentiable
            (x:real) [6]
    proof
      let x be real;
      !(g':real) (f':real).
          ((g:real->real) diffl (g':real)) (x:real)
          ==> ((f:real->real) diffl (f':real)) (x:real)
          ==> (?(l:real).
                   ((\(x:real).
                         (real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((f:real->real) (x:real))
                         ((real_sub:real->real->real)
                          ((g:real->real) (b:real))
                         ((g:real->real) (a:real))))
                         ((real_mul:real->real->real)
                          ((g:real->real) (x:real))
                         ((real_sub:real->real->real)
                          ((f:real->real) (b:real))
                         ((f:real->real) (a:real))))) diffl
                    (l:real))
                   (x:real)) [7]
      proof
        let g' f' be real;
        assume ((g:real->real) diffl (g':real)) (x:real) [8];
        assume ((f:real->real) diffl (f':real)) (x:real) [9];
        ((\(x:real).
              (real_sub:real->real->real)
              ((real_mul:real->real->real) ((f:real->real) (x:real))
              ((real_sub:real->real->real) ((g:real->real) (b:real))
              ((g:real->real) (a:real))))
              ((real_mul:real->real->real) ((g:real->real) (x:real))
              ((real_sub:real->real->real) ((f:real->real) (b:real))
              ((f:real->real) (a:real))))) diffl
         (real_sub:real->real->real)
         ((real_mul:real->real->real) (f':real)
         ((real_sub:real->real->real) ((g:real->real) (b:real))
         ((g:real->real) (a:real))))
         ((real_mul:real->real->real) (g':real)
         ((real_sub:real->real->real) ((f:real->real) (b:real))
         ((f:real->real) (a:real)))))
        (x:real) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] DIFF_CMUL; DIFF_SUB]),5,4,3,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f' * (g(b:real) - g a) - g' * (f b - f a)")),5,4,3,9,8,10;
      (?(l:real). ((f:real->real) diffl (l:real)) (x:real)) /\
      (?(l:real). ((g:real->real) diffl (l:real)) (x:real))
      ==> (?(l:real).
               ((\(x:real).
                     (real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:real->real) (x:real))
                     ((real_sub:real->real->real)
                      ((g:real->real) (b:real))
                     ((g:real->real) (a:real))))
                     ((real_mul:real->real->real)
                      ((g:real->real) (x:real))
                     ((real_sub:real->real->real)
                      ((f:real->real) (b:real))
                     ((f:real->real) (a:real))))) diffl
                (l:real))
               (x:real)) [11] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "f':real"))
     (X_CHOOSE_TAC (parse_term "g':real")))),5,4,3,7;
      (f:real->real) differentiable (x:real) /\
      (g:real->real) differentiable (x:real)
      ==> (\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real))))) differentiable
          (x:real) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [differentiable]),5,4,3,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),5,4,3,12;
    (real_lt:real->real->bool) (a:real) (b:real) /\
    (!(x:real).
         (real_le:real->real->bool) (a:real) (x:real) /\
         (real_le:real->real->bool) (x:real) (b:real)
         ==> (\(x:real).
                  (real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((f:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((g:real->real) (b:real))
                  ((g:real->real) (a:real))))
                  ((real_mul:real->real->real)
                   ((g:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((f:real->real) (b:real))
                  ((f:real->real) (a:real))))) contl
             (x:real)) /\
    (!(x:real).
         (real_lt:real->real->bool) (a:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (b:real)
         ==> (\(x:real).
                  (real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((f:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((g:real->real) (b:real))
                  ((g:real->real) (a:real))))
                  ((real_mul:real->real->real)
                   ((g:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((f:real->real) (b:real))
                  ((f:real->real) (a:real))))) differentiable
             (x:real)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CONT_SUB; CONT_MUL; CONT_CONST]),5,4,3,6;
    !(z:real).
        (?(l:real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((\(x:real).
                   (real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((f:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real))))
                   ((real_mul:real->real->real)
                    ((g:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real))))) diffl
              (l:real))
             (z:real) /\
             (real_sub:real->real->real)
             ((\(x:real).
                   (real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((f:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real))))
                   ((real_mul:real->real->real)
                    ((g:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))))
             (b:real))
             ((\(x:real).
                   (real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((f:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real))))
                   ((real_mul:real->real->real)
                    ((g:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))))
             (a:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
             (l:real))
        ==> (?(f':real) (g':real).
                 (real_lt:real->real->bool) (a:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (b:real) /\
                 ((f:real->real) diffl (f':real)) (z:real) /\
                 ((g:real->real) diffl (g':real)) (z:real) /\
                 (real_mul:real->real->real)
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real)))
                 (g':real) =
                 (real_mul:real->real->real)
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real)))
                 (f':real)) [14]
    proof
      let z be real;
      !(l:real).
          (l:real) = (real_of_num:num->real)0
          ==> ((\(x:real).
                    (real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((g:real->real) (b:real))
                    ((g:real->real) (a:real))))
                    ((real_mul:real->real->real)
                     ((g:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((f:real->real) (b:real))
                    ((f:real->real) (a:real))))) diffl
               (l:real))
              (z:real)
          ==> (real_lt:real->real->bool) (z:real) (b:real)
          ==> (real_lt:real->real->bool) (a:real) (z:real)
          ==> (?(f':real) (g':real).
                   (real_lt:real->real->bool) (a:real) (z:real) /\
                   (real_lt:real->real->bool) (z:real) (b:real) /\
                   ((f:real->real) diffl (f':real)) (z:real) /\
                   ((g:real->real) diffl (g':real)) (z:real) /\
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))
                   (g':real) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real)))
                   (f':real)) [15]
      proof
        let l be real;
        assume (l:real) = (real_of_num:num->real)0 [16];
        assume ((\(x:real).
                     (real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((f:real->real) (x:real))
                     ((real_sub:real->real->real)
                      ((g:real->real) (b:real))
                     ((g:real->real) (a:real))))
                     ((real_mul:real->real->real)
                      ((g:real->real) (x:real))
                     ((real_sub:real->real->real)
                      ((f:real->real) (b:real))
                     ((f:real->real) (a:real))))) diffl
                (l:real))
               (z:real) [17];
        assume (real_lt:real->real->bool) (z:real) (b:real) [18];
        assume (real_lt:real->real->bool) (a:real) (z:real) [19];
        ((\(x:real).
              (real_sub:real->real->real)
              ((real_mul:real->real->real) ((f:real->real) (x:real))
              ((real_sub:real->real->real) ((g:real->real) (b:real))
              ((g:real->real) (a:real))))
              ((real_mul:real->real->real) ((g:real->real) (x:real))
              ((real_sub:real->real->real) ((f:real->real) (b:real))
              ((f:real->real) (a:real))))) diffl
         (real_of_num:num->real)0)
        (z:real)
        ==> (?(f':real) (g':real).
                 (real_lt:real->real->bool) (a:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (b:real) /\
                 ((f:real->real) diffl (f':real)) (z:real) /\
                 ((g:real->real) diffl (g':real)) (z:real) /\
                 (real_mul:real->real->real)
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real)))
                 (g':real) =
                 (real_mul:real->real->real)
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real)))
                 (f':real)) [20]
        proof
          assume ((\(x:real).
                       (real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((f:real->real) (x:real))
                       ((real_sub:real->real->real)
                        ((g:real->real) (b:real))
                       ((g:real->real) (a:real))))
                       ((real_mul:real->real->real)
                        ((g:real->real) (x:real))
                       ((real_sub:real->real->real)
                        ((f:real->real) (b:real))
                       ((f:real->real) (a:real))))) diffl
                  (real_of_num:num->real)0)
                 (z:real) [21];
          !(g':real) (f':real).
              ((g:real->real) diffl (g':real)) (z:real)
              ==> ((f:real->real) diffl (f':real)) (z:real)
              ==> (?(f':real) (g':real).
                       ((f:real->real) diffl (f':real)) (z:real) /\
                       ((g:real->real) diffl (g':real)) (z:real) /\
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((f:real->real) (b:real))
                       ((f:real->real) (a:real)))
                       (g':real) =
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((g:real->real) (b:real))
                       ((g:real->real) (a:real)))
                       (f':real)) [22]
          proof
            let g' f' be real;
            assume ((g:real->real) diffl (g':real)) (z:real) [23];
            assume ((f:real->real) diffl (f':real)) (z:real) [24];
            ((\(x:real).
                  (real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((f:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((g:real->real) (b:real))
                  ((g:real->real) (a:real))))
                  ((real_mul:real->real->real)
                   ((g:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((f:real->real) (b:real))
                  ((f:real->real) (a:real))))) diffl
             (real_sub:real->real->real)
             ((real_mul:real->real->real) (f':real)
             ((real_sub:real->real->real) ((g:real->real) (b:real))
             ((g:real->real) (a:real))))
             ((real_mul:real->real->real) (g':real)
             ((real_sub:real->real->real) ((f:real->real) (b:real))
             ((f:real->real) (a:real)))))
            (z:real) /\
            ((\(x:real).
                  (real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((f:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((g:real->real) (b:real))
                  ((g:real->real) (a:real))))
                  ((real_mul:real->real->real)
                   ((g:real->real) (x:real))
                  ((real_sub:real->real->real)
                   ((f:real->real) (b:real))
                  ((f:real->real) (a:real))))) diffl
             (real_of_num:num->real)0)
            (z:real) [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ONCE_REWRITE_RULE [REAL_MUL_SYM] DIFF_CMUL; DIFF_SUB]),5,4,19,18,21,24,23;
            ?(x:real).
                ((\(x:real).
                      (real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((f:real->real) (x:real))
                      ((real_sub:real->real->real)
                       ((g:real->real) (b:real))
                      ((g:real->real) (a:real))))
                      ((real_mul:real->real->real)
                       ((g:real->real) (x:real))
                      ((real_sub:real->real->real)
                       ((f:real->real) (b:real))
                      ((f:real->real) (a:real))))) diffl
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real) (f':real)
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real))))
                 ((real_mul:real->real->real) (g':real)
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real)))))
                (x:real) /\
                ((\(x:real).
                      (real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((f:real->real) (x:real))
                      ((real_sub:real->real->real)
                       ((g:real->real) (b:real))
                      ((g:real->real) (a:real))))
                      ((real_mul:real->real->real)
                       ((g:real->real) (x:real))
                      ((real_sub:real->real->real)
                       ((f:real->real) (b:real))
                      ((f:real->real) (a:real))))) diffl
                 (real_of_num:num->real)0)
                (x:real) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:real")),5,4,19,18,21,24,23,25;
            ?(f'':real->real) (x:real).
                ((f'':real->real) diffl
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real) (f':real)
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real))))
                 ((real_mul:real->real->real) (g':real)
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real)))))
                (x:real) /\
                ((f'':real->real) diffl (real_of_num:num->real)0)
                (x:real) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\x:real. f(x) * (g(b) - g(a)) - g(x) * (f(b) - f(a))")),5,4,19,18,21,24,23,26;
            (real_sub:real->real->real)
            ((real_mul:real->real->real) (f':real)
            ((real_sub:real->real->real) ((g:real->real) (b:real))
            ((g:real->real) (a:real))))
            ((real_mul:real->real->real) (g':real)
            ((real_sub:real->real->real) ((f:real->real) (b:real))
            ((f:real->real) (a:real)))) =
            (real_of_num:num->real)0 [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_UNIQ),5,4,19,18,21,24,23,27;
            (real_mul:real->real->real) (f':real)
            ((real_sub:real->real->real) ((g:real->real) (b:real))
            ((g:real->real) (a:real))) =
            (real_mul:real->real->real) (g':real)
            ((real_sub:real->real->real) ((f:real->real) (b:real))
            ((f:real->real) (a:real))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_0]),5,4,19,18,21,24,23,28;
            (real_mul:real->real->real) (g':real)
            ((real_sub:real->real->real) ((f:real->real) (b:real))
            ((f:real->real) (a:real))) =
            (real_mul:real->real->real) (f':real)
            ((real_sub:real->real->real) ((g:real->real) (b:real))
            ((g:real->real) (a:real))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,19,18,21,24,23,29;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((f:real->real) (b:real))
            ((f:real->real) (a:real)))
            (g':real) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((g:real->real) (b:real))
            ((g:real->real) (a:real)))
            (f':real) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),5,4,19,18,21,24,23,30;
            ((f:real->real) diffl (f':real)) (z:real) /\
            ((g:real->real) diffl (g':real)) (z:real) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((f:real->real) (b:real))
            ((f:real->real) (a:real)))
            (g':real) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((g:real->real) (b:real))
            ((g:real->real) (a:real)))
            (f':real) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,19,18,21,24,23,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "f':real"; parse_term "g':real"]),5,4,19,18,21,24,23,32;
          (?(l:real). ((f:real->real) diffl (l:real)) (z:real)) /\
          (?(l:real). ((g:real->real) diffl (l:real)) (z:real))
          ==> (?(f':real) (g':real).
                   ((f:real->real) diffl (f':real)) (z:real) /\
                   ((g:real->real) diffl (g':real)) (z:real) /\
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))
                   (g':real) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real)))
                   (f':real)) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "f':real"))
     (X_CHOOSE_TAC (parse_term "g':real")))),5,4,19,18,21,22;
          ((real_lt:real->real->bool) (a:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (b:real)
           ==> (f:real->real) differentiable (z:real) /\
               (g:real->real) differentiable (z:real))
          ==> (?(f':real) (g':real).
                   (real_lt:real->real->bool) (a:real) (z:real) /\
                   (real_lt:real->real->bool) (z:real) (b:real) /\
                   ((f:real->real) diffl (f':real)) (z:real) /\
                   ((g:real->real) diffl (g':real)) (z:real) /\
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))
                   (g':real) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real)))
                   (f':real)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [differentiable]),5,4,19,18,21,33;
          (!(x:real).
               (real_lt:real->real->bool) (a:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real)
               ==> (f:real->real) differentiable (x:real) /\
                   (g:real->real) differentiable (x:real))
          ==> (?(f':real) (g':real).
                   (real_lt:real->real->bool) (a:real) (z:real) /\
                   (real_lt:real->real->bool) (z:real) (b:real) /\
                   ((f:real->real) diffl (f':real)) (z:real) /\
                   ((g:real->real) diffl (g':real)) (z:real) /\
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real)))
                   (g':real) =
                   (real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real)))
                   (f':real)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:real")))),5,4,19,18,21,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x. a < x /\\ x < b ==> f differentiable x /\\ g differentiable x")),5,4,3,19,18,21,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "l = &0") SUBST_ALL_TAC),5,4,3,19,18,17,16,20;
      (?(l:real).
           (real_lt:real->real->bool) (a:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (b:real) /\
           ((\(x:real).
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real) ((f:real->real) (x:real))
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real))))
                 ((real_mul:real->real->real) ((g:real->real) (x:real))
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real))))) diffl
            (l:real))
           (z:real) /\
           (l:real) = (real_of_num:num->real)0)
      ==> (?(f':real) (g':real).
               (real_lt:real->real->bool) (a:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (b:real) /\
               ((f:real->real) diffl (f':real)) (z:real) /\
               ((g:real->real) diffl (g':real)) (z:real) /\
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))
               (g':real) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real)))
               (f':real)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:real") STRIP_ASSUME_TAC)),5,4,3,15;
      (?(l:real).
           (real_lt:real->real->bool) (a:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (b:real) /\
           ((\(x:real).
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real) ((f:real->real) (x:real))
                 ((real_sub:real->real->real) ((g:real->real) (b:real))
                 ((g:real->real) (a:real))))
                 ((real_mul:real->real->real) ((g:real->real) (x:real))
                 ((real_sub:real->real->real) ((f:real->real) (b:real))
                 ((f:real->real) (a:real))))) diffl
            (l:real))
           (z:real) /\
           (real_mul:real->real->real)
           ((real_sub:real->real->real) (b:real) (a:real))
           (l:real) =
           (real_of_num:num->real)0)
      ==> (?(f':real) (g':real).
               (real_lt:real->real->bool) (a:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (b:real) /\
               ((f:real->real) diffl (f':real)) (z:real) /\
               ((g:real->real) diffl (g':real)) (z:real) /\
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))
               (g':real) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real)))
               (f':real)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ENTIRE; REAL_SUB_0; REAL_LT_IMP_NE]),5,4,3,36;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(fb * (gb - ga) - gb * (fb - fa)) -\n    (fa * (gb - ga) - ga * (fb - fa)) = y <=> y = &0")])),5,4,3,37;
    (?(z:real) (l:real).
         (real_lt:real->real->bool) (a:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (b:real) /\
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real))))) diffl
          (l:real))
         (z:real) /\
         (real_sub:real->real->real)
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))))
         (b:real))
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))))
         (a:real)) =
         (real_mul:real->real->real)
         ((real_sub:real->real->real) (b:real) (a:real))
         (l:real))
    ==> (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (b:real))
             ((f:real->real) (a:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (b:real))
             ((g:real->real) (a:real)))
             (f':real)) [38]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),5,4,3,14;
    (?(l:real) (z:real).
         (real_lt:real->real->bool) (a:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (b:real) /\
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real))))) diffl
          (l:real))
         (z:real) /\
         (real_sub:real->real->real)
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))))
         (b:real))
         ((\(x:real).
               (real_sub:real->real->real)
               ((real_mul:real->real->real) ((f:real->real) (x:real))
               ((real_sub:real->real->real) ((g:real->real) (b:real))
               ((g:real->real) (a:real))))
               ((real_mul:real->real->real) ((g:real->real) (x:real))
               ((real_sub:real->real->real) ((f:real->real) (b:real))
               ((f:real->real) (a:real)))))
         (a:real)) =
         (real_mul:real->real->real)
         ((real_sub:real->real->real) (b:real) (a:real))
         (l:real))
    ==> (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (b:real))
             ((f:real->real) (a:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (b:real))
             ((g:real->real) (a:real)))
             (f':real)) [39]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM])),5,4,3,38;
    ((real_lt:real->real->bool) (a:real) (b:real) /\
     (!(x:real).
          (real_le:real->real->bool) (a:real) (x:real) /\
          (real_le:real->real->bool) (x:real) (b:real)
          ==> (\(x:real).
                   (real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((f:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real))))
                   ((real_mul:real->real->real)
                    ((g:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real))))) contl
              (x:real)) /\
     (!(x:real).
          (real_lt:real->real->bool) (a:real) (x:real) /\
          (real_lt:real->real->bool) (x:real) (b:real)
          ==> (\(x:real).
                   (real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((f:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((g:real->real) (b:real))
                   ((g:real->real) (a:real))))
                   ((real_mul:real->real->real)
                    ((g:real->real) (x:real))
                   ((real_sub:real->real->real)
                    ((f:real->real) (b:real))
                   ((f:real->real) (a:real))))) differentiable
              (x:real))
     ==> (?(l:real) (z:real).
              (real_lt:real->real->bool) (a:real) (z:real) /\
              (real_lt:real->real->bool) (z:real) (b:real) /\
              ((\(x:real).
                    (real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((g:real->real) (b:real))
                    ((g:real->real) (a:real))))
                    ((real_mul:real->real->real)
                     ((g:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((f:real->real) (b:real))
                    ((f:real->real) (a:real))))) diffl
               (l:real))
              (z:real) /\
              (real_sub:real->real->real)
              ((\(x:real).
                    (real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((g:real->real) (b:real))
                    ((g:real->real) (a:real))))
                    ((real_mul:real->real->real)
                     ((g:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((f:real->real) (b:real))
                    ((f:real->real) (a:real)))))
              (b:real))
              ((\(x:real).
                    (real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((f:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((g:real->real) (b:real))
                    ((g:real->real) (a:real))))
                    ((real_mul:real->real->real)
                     ((g:real->real) (x:real))
                    ((real_sub:real->real->real)
                     ((f:real->real) (b:real))
                    ((f:real->real) (a:real)))))
              (a:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (b:real) (a:real))
              (l:real)))
    ==> (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (a:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (b:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (b:real))
             ((f:real->real) (a:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (b:real))
             ((g:real->real) (a:real)))
             (f':real)) [40]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC)),5,4,3,13,39;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "\\x:real. f(x) * (g(b) - g(a)) - g(x) * (f(b) - f(a))";
     parse_term "a:real";
     parse_term "b:real"] MVT)),5,4,3,40;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First, assume f and g actually take value zero at c.                      *)
(* ------------------------------------------------------------------------- *)

let LHOPITAL_WEAK = Miz3_inline.prove
 (`!f g f' g' c L d.
        &0 < d /\
        (!x. &0 < abs(x - c) /\ abs(x - c) < d
             ==> (f diffl f'(x)) x /\ (g diffl g'(x)) x /\ ~(g'(x) = &0)) /\
        f(c) = &0 /\ g(c) = &0 /\ (f --> &0) c /\ (g --> &0) c /\
        ((\x. f'(x) / g'(x)) --> L) c
        ==> ((\x. f(x) / g(x)) --> L) c`,
  ("@binding:100/lhopital.ml:59:4:LHOPITAL_WEAK:0", {miz|!(f:real->real) (g:real->real) 
    (f':real->real) (g':real->real) 
    (c:real) (L:real) (d:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
    (!(x:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real))) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real)))
         (d:real)
         ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real) /\
             ((g:real->real) diffl (g':real->real) (x:real)) (x:real) /\
             ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
    (f:real->real) (c:real) = (real_of_num:num->real)0 /\
    (g:real->real) (c:real) = (real_of_num:num->real)0 /\
    ((f:real->real) tends_real_real (real_of_num:num->real)0) (c:real) /\
    ((g:real->real) tends_real_real (real_of_num:num->real)0) (c:real) /\
    ((\(x:real).
          (real_div:real->real->real) ((f':real->real) (x:real))
          ((g':real->real) (x:real))) tends_real_real
     (L:real))
    (c:real)
    ==> ((\(x:real).
              (real_div:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real))) tends_real_real
         (L:real))
        (c:real) [1]
proof
  !(f':real->real) (g':real->real) 
      (f:real->real) (g:real->real) 
      (d:real) (L:real) (c:real).
      ((\(x:real).
            (real_div:real->real->real) ((f':real->real) (x:real))
            ((g':real->real) (x:real))) tends_real_real
       (L:real))
      (c:real)
      ==> ((g:real->real) tends_real_real (real_of_num:num->real)0)
          (c:real)
      ==> ((f:real->real) tends_real_real (real_of_num:num->real)0)
          (c:real)
      ==> (g:real->real) (c:real) = (real_of_num:num->real)0
      ==> (f:real->real) (c:real) = (real_of_num:num->real)0
      ==> (!(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real)))
               (d:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real) /\
                   ((g:real->real) diffl (g':real->real) (x:real))
                   (x:real) /\
                   ~((g':real->real) (x:real) =
                     (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real)
      ==> ((\(x:real).
                (real_div:real->real->real) ((f:real->real) (x:real))
                ((g:real->real) (x:real))) tends_real_real
           (L:real))
          (c:real) [2]
  proof
    let f' g' f g be real->real;
    let d L c be real;
    assume ((\(x:real).
                 (real_div:real->real->real) ((f':real->real) (x:real))
                 ((g':real->real) (x:real))) tends_real_real
            (L:real))
           (c:real) [3];
    assume ((g:real->real) tends_real_real (real_of_num:num->real)0)
           (c:real) [4];
    assume ((f:real->real) tends_real_real (real_of_num:num->real)0)
           (c:real) [5];
    assume (g:real->real) (c:real) = (real_of_num:num->real)0 [6];
    assume (f:real->real) (c:real) = (real_of_num:num->real)0 [7];
    assume !(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real)))
               (d:real)
               ==> ((f:real->real) diffl (f':real->real) (x:real))
                   (x:real) /\
                   ((g:real->real) diffl (g':real->real) (x:real))
                   (x:real) /\
                   ~((g':real->real) (x:real) =
                     (real_of_num:num->real)0) [8];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d:real) [9];
    !(x:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (c:real))) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (c:real)))
        (d:real)
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [10]
    proof
      let x be real;
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (c:real) (d:real))
      ==> (real_lt:real->real->bool) (c:real) (x:real)
      ==> (?(z:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_mul:real->real->real) ((f:real->real) (x:real))
               ((g':real->real) (z:real)) =
               (real_mul:real->real->real) ((f':real->real) (z:real))
               ((g:real->real) (x:real))) [11]
      proof
        assume (real_lt:real->real->bool) (x:real)
               ((real_add:real->real->real) (c:real) (d:real)) [12];
        assume (real_lt:real->real->bool) (c:real) (x:real) [13];
        (!(x':real).
             ((real_lt:real->real->bool) (c:real) (x':real) \/
              (c:real) = (x':real)) /\
             (real_le:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (c:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CONTL_LIM;
  DIFF_CONT;
  REAL_LT_IMP_LE;
  differentiable;
  REAL_ARITH
    (parse_term
       "c < z /\\ z <= x /\\ x < c + d ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,13,12;
        (!(x':real).
             (real_le:real->real->bool) (c:real) (x':real) /\
             (real_le:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (c:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [15] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINDER_CONV) (funpow 2 LAND_CONV))
  [REAL_LE_LT]),9,8,7,6,5,4,3,13,12,14;
        (real_lt:real->real->bool) (c:real) (x:real) /\
        (!(x':real).
             (real_le:real->real->bool) (c:real) (x':real) /\
             (real_le:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (c:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (x:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,3,13,12,15;
        !(z:real).
            (?(f':real) (g':real).
                 (real_lt:real->real->bool) (c:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (x:real) /\
                 ((f:real->real) diffl (f':real)) (z:real) /\
                 ((g:real->real) diffl (g':real)) (z:real) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 (g':real) =
                 (real_mul:real->real->real) ((g:real->real) (x:real))
                 (f':real))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (z:real) (c:real))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (z:real) (c:real)))
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real))) /\
                (real_mul:real->real->real) ((f:real->real) (x:real))
                ((g':real->real) (z:real)) =
                (real_mul:real->real->real) ((f':real->real) (z:real))
                ((g:real->real) (x:real)) [17]
        proof
          let z be real;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (x:real)
              ==> (real_lt:real->real->bool) (c:real) (z:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real))) [18]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [19];
            assume ((g:real->real) diffl (g'':real)) (z:real) [20];
            assume ((f:real->real) diffl (f'':real)) (z:real) [21];
            assume (real_lt:real->real->bool) (z:real) (x:real) [22];
            assume (real_lt:real->real->bool) (c:real) (z:real) [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,3,13,12,23,22,21,20,19;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (x:real)
              ==> (real_lt:real->real->bool) (c:real) (z:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real)))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real))) [24]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [25];
            assume ((g:real->real) diffl (g'':real)) (z:real) [26];
            assume ((f:real->real) diffl (f'':real)) (z:real) [27];
            assume (real_lt:real->real->bool) (z:real) (x:real) [28];
            assume (real_lt:real->real->bool) (c:real) (z:real) [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,3,13,12,29,28,27,26,25;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (x:real)
              ==> (real_lt:real->real->bool) (c:real) (z:real)
              ==> (real_mul:real->real->real) ((f:real->real) (x:real))
                  ((g':real->real) (z:real)) =
                  (real_mul:real->real->real) ((g:real->real) (x:real))
                  ((f':real->real) (z:real)) [30]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [31];
            assume ((g:real->real) diffl (g'':real)) (z:real) [32];
            assume ((f:real->real) diffl (f'':real)) (z:real) [33];
            assume (real_lt:real->real->bool) (z:real) (x:real) [34];
            assume (real_lt:real->real->bool) (c:real) (z:real) [35];
            (real_mul:real->real->real) ((f:real->real) (x:real))
            (g'':real) =
            (real_mul:real->real->real) ((f:real->real) (x:real))
            ((g':real->real) (z:real)) [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIFF_UNIQ;
  REAL_ARITH
    (parse_term
       "c < z /\\ z < x /\\ x < c + d ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,13,12,35,34,33,32;
            (real_mul:real->real->real) ((g:real->real) (x:real))
            (f'':real) =
            (real_mul:real->real->real) ((g:real->real) (x:real))
            ((f':real->real) (z:real)) [37]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIFF_UNIQ;
  REAL_ARITH
    (parse_term
       "c < z /\\ z < x /\\ x < c + d ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,13,12,35,34,33,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  (fun th -> then_ (then_ (MP_TAC th) (MATCH_MP_TAC EQ_IMP)) BINOP_TAC)),9,8,7,6,5,4,3,13,12,35,34,33,32,31,36,37;
          (?(f':real) (g':real).
               (real_lt:real->real->bool) (c:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (x:real) /\
               ((f:real->real) diffl (f':real)) (z:real) /\
               ((g:real->real) diffl (g':real)) (z:real) /\
               (real_mul:real->real->real) ((f:real->real) (x:real))
               (g':real) =
               (real_mul:real->real->real) ((g:real->real) (x:real))
               (f':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (c:real))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (c:real)))
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (real_mul:real->real->real) ((f:real->real) (x:real))
              ((g':real->real) (z:real)) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              ((f':real->real) (z:real)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),9,8,7,6,5,4,3,13,12,18,24,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 4 RAND_CONV) [REAL_MUL_SYM]),9,8,7,6,5,4,3,13,12,38;
        (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (c:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (x:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real) ((f:real->real) (x:real))
             (g':real) =
             (real_mul:real->real->real) ((g:real->real) (x:real))
             (f':real))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,8,7,6,5,4,3,13,12,17;
        (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (c:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (x:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (x:real))
             ((f:real->real) (c:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (x:real))
             ((g:real->real) (c:real)))
             (f':real))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_RZERO]),9,8,7,6,5,4,3,13,12,39;
        ((real_lt:real->real->bool) (c:real) (x:real) /\
         (!(x':real).
              (real_le:real->real->bool) (c:real) (x':real) /\
              (real_le:real->real->bool) (x':real) (x:real)
              ==> (f:real->real) contl (x':real) /\
                  (g:real->real) contl (x':real)) /\
         (!(x':real).
              (real_lt:real->real->bool) (c:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (x:real)
              ==> (f:real->real) differentiable (x':real) /\
                  (g:real->real) differentiable (x':real))
         ==> (?(z:real) (f':real) (g':real).
                  (real_lt:real->real->bool) (c:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  ((f:real->real) diffl (f':real)) (z:real) /\
                  ((g:real->real) diffl (g':real)) (z:real) /\
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((f:real->real) (x:real))
                  ((f:real->real) (c:real)))
                  (g':real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((g:real->real) (x:real))
                  ((g:real->real) (c:real)))
                  (f':real)))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,3,13,12,16,40;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:real->real";
     parse_term "g:real->real";
     parse_term "c:real";
     parse_term "x:real"] MVT2)),9,8,7,6,5,4,3,13,12,41;
      (real_lt:real->real->bool) (x:real) (c:real)
      ==> (real_lt:real->real->bool)
          ((real_sub:real->real->real) (c:real) (d:real))
          (x:real)
      ==> (?(z:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_mul:real->real->real) ((f:real->real) (x:real))
               ((g':real->real) (z:real)) =
               (real_mul:real->real->real) ((f':real->real) (z:real))
               ((g:real->real) (x:real))) [42]
      proof
        assume (real_lt:real->real->bool) (x:real) (c:real) [43];
        assume (real_lt:real->real->bool)
               ((real_sub:real->real->real) (c:real) (d:real))
               (x:real) [44];
        (!(x':real).
             (real_le:real->real->bool) (x:real) (x':real) /\
             ((real_lt:real->real->bool) (x':real) (c:real) \/
              (x':real) = (c:real))
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (x:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (c:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CONTL_LIM;
  DIFF_CONT;
  REAL_LT_IMP_LE;
  differentiable;
  REAL_ARITH
    (parse_term
       "c - d < x /\\ x <= z /\\ z < c ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,44,43;
        (!(x':real).
             (real_le:real->real->bool) (x:real) (x':real) /\
             (real_le:real->real->bool) (x':real) (c:real)
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (x:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (c:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [46] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) RAND_CONV)
  [REAL_LE_LT]),9,8,7,6,5,4,3,44,43,45;
        (real_lt:real->real->bool) (x:real) (c:real) /\
        (!(x':real).
             (real_le:real->real->bool) (x:real) (x':real) /\
             (real_le:real->real->bool) (x':real) (c:real)
             ==> (f:real->real) contl (x':real) /\
                 (g:real->real) contl (x':real)) /\
        (!(x':real).
             (real_lt:real->real->bool) (x:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (c:real)
             ==> (f:real->real) differentiable (x':real) /\
                 (g:real->real) differentiable (x':real)) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,3,44,43,46;
        !(z:real).
            (?(f':real) (g':real).
                 (real_lt:real->real->bool) (x:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (c:real) /\
                 ((f:real->real) diffl (f':real)) (z:real) /\
                 ((g:real->real) diffl (g':real)) (z:real) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 (g':real) =
                 (real_mul:real->real->real) ((g:real->real) (x:real))
                 (f':real))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (z:real) (c:real))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (z:real) (c:real)))
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real))) /\
                (real_mul:real->real->real) ((f:real->real) (x:real))
                ((g':real->real) (z:real)) =
                (real_mul:real->real->real) ((f':real->real) (z:real))
                ((g:real->real) (x:real)) [48]
        proof
          let z be real;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (c:real)
              ==> (real_lt:real->real->bool) (x:real) (z:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real))) [49]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [50];
            assume ((g:real->real) diffl (g'':real)) (z:real) [51];
            assume ((f:real->real) diffl (f'':real)) (z:real) [52];
            assume (real_lt:real->real->bool) (z:real) (c:real) [53];
            assume (real_lt:real->real->bool) (x:real) (z:real) [54];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,3,44,43,54,53,52,51,50;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (c:real)
              ==> (real_lt:real->real->bool) (x:real) (z:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real)))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real))) [55]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [56];
            assume ((g:real->real) diffl (g'':real)) (z:real) [57];
            assume ((f:real->real) diffl (f'':real)) (z:real) [58];
            assume (real_lt:real->real->bool) (z:real) (c:real) [59];
            assume (real_lt:real->real->bool) (x:real) (z:real) [60];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,3,44,43,60,59,58,57,56;
          !(g'':real) (f'':real).
              (real_mul:real->real->real) ((f:real->real) (x:real))
              (g'':real) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              (f'':real)
              ==> ((g:real->real) diffl (g'':real)) (z:real)
              ==> ((f:real->real) diffl (f'':real)) (z:real)
              ==> (real_lt:real->real->bool) (z:real) (c:real)
              ==> (real_lt:real->real->bool) (x:real) (z:real)
              ==> (real_mul:real->real->real) ((f:real->real) (x:real))
                  ((g':real->real) (z:real)) =
                  (real_mul:real->real->real) ((g:real->real) (x:real))
                  ((f':real->real) (z:real)) [61]
          proof
            let g'' f'' be real;
            assume (real_mul:real->real->real)
                   ((f:real->real) (x:real))
                   (g'':real) =
                   (real_mul:real->real->real)
                   ((g:real->real) (x:real))
                   (f'':real) [62];
            assume ((g:real->real) diffl (g'':real)) (z:real) [63];
            assume ((f:real->real) diffl (f'':real)) (z:real) [64];
            assume (real_lt:real->real->bool) (z:real) (c:real) [65];
            assume (real_lt:real->real->bool) (x:real) (z:real) [66];
            (real_mul:real->real->real) ((f:real->real) (x:real))
            (g'':real) =
            (real_mul:real->real->real) ((f:real->real) (x:real))
            ((g':real->real) (z:real)) [67]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIFF_UNIQ;
  REAL_ARITH
    (parse_term
       "c - d < x /\\ x < z /\\ z < c\n          ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,44,43,66,65,64,63;
            (real_mul:real->real->real) ((g:real->real) (x:real))
            (f'':real) =
            (real_mul:real->real->real) ((g:real->real) (x:real))
            ((f':real->real) (z:real)) [68]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIFF_UNIQ;
  REAL_ARITH
    (parse_term
       "c - d < x /\\ x < z /\\ z < c\n          ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,3,44,43,66,65,64,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  (fun th -> then_ (then_ (MP_TAC th) (MATCH_MP_TAC EQ_IMP)) BINOP_TAC)),9,8,7,6,5,4,3,44,43,66,65,64,63,62,67,68;
          (?(f':real) (g':real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (c:real) /\
               ((f:real->real) diffl (f':real)) (z:real) /\
               ((g:real->real) diffl (g':real)) (z:real) /\
               (real_mul:real->real->real) ((f:real->real) (x:real))
               (g':real) =
               (real_mul:real->real->real) ((g:real->real) (x:real))
               (f':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (c:real))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real) (c:real)))
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (real_mul:real->real->real) ((f:real->real) (x:real))
              ((g':real->real) (z:real)) =
              (real_mul:real->real->real) ((g:real->real) (x:real))
              ((f':real->real) (z:real)) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),9,8,7,6,5,4,3,44,43,49,55,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 4 RAND_CONV) [REAL_MUL_SYM]),9,8,7,6,5,4,3,44,43,69;
        (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (c:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real) ((f:real->real) (x:real))
             (g':real) =
             (real_mul:real->real->real) ((g:real->real) (x:real))
             (f':real))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,8,7,6,5,4,3,44,43,48;
        (?(z:real) (f':real) (g':real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (c:real) /\
             ((f:real->real) diffl (f':real)) (z:real) /\
             ((g:real->real) diffl (g':real)) (z:real) /\
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((f:real->real) (c:real))
             ((f:real->real) (x:real)))
             (g':real) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((g:real->real) (c:real))
             ((g:real->real) (x:real)))
             (f':real))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LZERO; REAL_MUL_LNEG; REAL_EQ_NEG2]),9,8,7,6,5,4,3,44,43,70;
        ((real_lt:real->real->bool) (x:real) (c:real) /\
         (!(x':real).
              (real_le:real->real->bool) (x:real) (x':real) /\
              (real_le:real->real->bool) (x':real) (c:real)
              ==> (f:real->real) contl (x':real) /\
                  (g:real->real) contl (x':real)) /\
         (!(x':real).
              (real_lt:real->real->bool) (x:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (c:real)
              ==> (f:real->real) differentiable (x':real) /\
                  (g:real->real) differentiable (x':real))
         ==> (?(z:real) (f':real) (g':real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (c:real) /\
                  ((f:real->real) diffl (f':real)) (z:real) /\
                  ((g:real->real) diffl (g':real)) (z:real) /\
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((f:real->real) (c:real))
                  ((f:real->real) (x:real)))
                  (g':real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((g:real->real) (c:real))
                  ((g:real->real) (x:real)))
                  (f':real)))
        ==> (?(z:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (z:real) (c:real)))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_mul:real->real->real) ((f:real->real) (x:real))
                 ((g':real->real) (z:real)) =
                 (real_mul:real->real->real) ((f':real->real) (z:real))
                 ((g:real->real) (x:real))) [72]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,3,44,43,47,71;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "f:real->real";
     parse_term "g:real->real";
     parse_term "x:real";
     parse_term "c:real"] MVT2)),9,8,7,6,5,4,3,44,43,72;
      (real_lt:real->real->bool) (c:real) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (c:real) (d:real)) \/
      (real_lt:real->real->bool)
      ((real_sub:real->real->real) (c:real) (d:real))
      (x:real) /\
      (real_lt:real->real->bool) (x:real) (c:real)
      ==> (?(z:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (z:real) (c:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_mul:real->real->real) ((f:real->real) (x:real))
               ((g':real->real) (z:real)) =
               (real_mul:real->real->real) ((f':real->real) (z:real))
               ((g:real->real) (x:real))) [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),9,8,7,6,5,4,3,11,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "&0 < abs(x - c) /\\ abs(x - c) < d\n      ==> c < x /\\ x < c + d \\/ c - d < x /\\ x < c"))))),9,8,7,6,5,4,3,73;
    (!(x:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real))) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real)))
         (d:real)
         ==> (?(z:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real))) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (z:real) (c:real)))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real))) /\
                  (real_mul:real->real->real) ((f:real->real) (x:real))
                  ((g':real->real) (z:real)) =
                  (real_mul:real->real->real)
                  ((f':real->real) (z:real))
                  ((g:real->real) (x:real))))
    ==> ((\(x:real).
              (real_div:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real))) tends_real_real
         (L:real))
        (c:real) [74]
    proof
      assume !(x:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real)))
                 (d:real)
                 ==> (?(z:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (z:real)
                          (c:real))) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (z:real)
                          (c:real)))
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (c:real))) /\
                          (real_mul:real->real->real)
                          ((f:real->real) (x:real))
                          ((g':real->real) (z:real)) =
                          (real_mul:real->real->real)
                          ((f':real->real) (z:real))
                          ((g:real->real) (x:real))) [75];
      !(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real))) [76]
      proof
        let e be real;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(x:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (c:real))) /\
                      (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (c:real)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((f:real->real) (x:real))
                           ((g:real->real) (x:real)))
                          (L:real)))
                          (e:real))) [77]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real) [78];
          !(r:real).
              (!(x:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real))) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   (r:real)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((f':real->real) (x:real))
                        ((g':real->real) (x:real)))
                       (L:real)))
                       (e:real))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_div:real->real->real)
                                  ((f:real->real) (x:real))
                                 ((g:real->real) (x:real)))
                                (L:real)))
                                (e:real))) [79]
          proof
            let r be real;
            assume !(x:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (c:real))) /\
                       (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (c:real)))
                       (r:real)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((f':real->real) (x:real))
                            ((g':real->real) (x:real)))
                           (L:real)))
                           (e:real) [80];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r:real) [81];
            !(k:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (k:real) /\
                (real_lt:real->real->bool) (k:real) (d:real) /\
                (real_lt:real->real->bool) (k:real) (r:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (k:real) /\
                    (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real)))
                         (k:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_div:real->real->real)
                               ((f:real->real) (x:real))
                              ((g:real->real) (x:real)))
                             (L:real)))
                             (e:real)) [82]
            proof
              let k be real;
              (real_lt:real->real->bool) (k:real) (r:real)
              ==> (real_lt:real->real->bool) (k:real) (d:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real) /\
                  (!(x:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (c:real))) /\
                       (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (c:real)))
                       (k:real)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((f:real->real) (x:real))
                            ((g:real->real) (x:real)))
                           (L:real)))
                           (e:real)) [83]
              proof
                assume (real_lt:real->real->bool) (k:real) (r:real) [84];
                assume (real_lt:real->real->bool) (k:real) (d:real) [85];
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (k:real) [86];
                !(x:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real))) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real)))
                    (k:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f:real->real) (x:real))
                         ((g:real->real) (x:real)))
                        (L:real)))
                        (e:real) [87]
                proof
                  let x be real;
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real)))
                  (k:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (c:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((f:real->real) (x:real))
                       ((g:real->real) (x:real)))
                      (L:real)))
                      (e:real) [88]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (k:real) [89];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) [90];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real))) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real)))
                    (d:real) [91]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89;
                    !(z:real).
                        (real_mul:real->real->real)
                        ((f:real->real) (x:real))
                        ((g':real->real) (z:real)) =
                        (real_mul:real->real->real)
                        ((f':real->real) (z:real))
                        ((g:real->real) (x:real))
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (z:real)
                            (c:real)))
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real)))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (z:real)
                            (c:real)))
                        ==> (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real)))
                                 (r:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((real_div:real->real->real)
                                       ((f':real->real) (x:real))
                                      ((g':real->real) (x:real)))
                                     (L:real)))
                                     (e:real))
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real) [92]
                    proof
                      let z be real;
                      assume (real_mul:real->real->real)
                             ((f:real->real) (x:real))
                             ((g':real->real) (z:real)) =
                             (real_mul:real->real->real)
                             ((f':real->real) (z:real))
                             ((g:real->real) (x:real)) [93];
                      assume (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (z:real)
                             (c:real)))
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) [94];
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (z:real)
                             (c:real))) [95];
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (z:real) (c:real))) /\
                      (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (z:real) (c:real)))
                      (r:real) [96]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93;
                      ~((g':real->real) (z:real) =
                        (real_of_num:num->real)0) [97]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_TRANS]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93;
                      (g:real->real) (x:real) =
                      (real_of_num:num->real)0
                      ==> (real_lt:real->real->bool) (c:real) (x:real)
                      ==> (F:bool) [98]
                      proof
                        assume (g:real->real) (x:real) =
                               (real_of_num:num->real)0 [99];
                        assume (real_lt:real->real->bool) (c:real)
                               (x:real) [100];
                        !(x':real).
                            (real_le:real->real->bool) (c:real)
                            (x':real) /\
                            (real_le:real->real->bool) (x':real)
                            (x:real)
                            ==> (g:real->real) contl (x':real) [101]
                        proof
                          let x' be real;
                          ((real_lt:real->real->bool) (c:real)
                           (x':real) \/
                           (c:real) = (x':real)) /\
                          (real_le:real->real->bool) (x':real) (x:real)
                          ==> (g:real->real) contl (x':real) [102]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CONTL_LIM;
  DIFF_CONT;
  REAL_LT_TRANS;
  REAL_ARITH
    (parse_term
       "c < z /\\ z <= x /\\ abs(x - c) < d\n        ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [REAL_LE_LT]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,102;
                        !(x':real).
                            (real_lt:real->real->bool) (c:real)
                            (x':real) /\
                            (real_lt:real->real->bool) (x':real)
                            (x:real)
                            ==> (g:real->real) differentiable (x':real) [103]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [differentiable;
  REAL_LT_TRANS;
  REAL_ARITH
    (parse_term
       "c < z /\\ z < x /\\ abs(x - c) < d\n        ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99;
                        !(w:real).
                            ~((real_lt:real->real->bool) (c:real)
                              (w:real) /\
                              (real_lt:real->real->bool) (w:real)
                              (x:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (w:real)) [104]
                        proof
                          let w be real;
                          ((g:real->real) diffl
                           (real_of_num:num->real)0)
                          (w:real)
                          ==> (real_lt:real->real->bool) (w:real)
                              (x:real)
                          ==> (real_lt:real->real->bool) (c:real)
                              (w:real)
                          ==> (F:bool) [105]
                          proof
                            assume ((g:real->real) diffl
                                    (real_of_num:num->real)0)
                                   (w:real) [106];
                            assume (real_lt:real->real->bool) (w:real)
                                   (x:real) [107];
                            assume (real_lt:real->real->bool) (c:real)
                                   (w:real) [108];
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (w:real)
                            (c:real))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (w:real)
                            (c:real)))
                            (d:real) [109]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,108,107,106;
                            ((f:real->real) diffl
                             (f':real->real) (w:real))
                            (w:real) /\
                            ((g:real->real) diffl
                             (g':real->real) (w:real))
                            (w:real) /\
                            ~((g':real->real) (w:real) =
                              (real_of_num:num->real)0)
                            ==> (F:bool) [110]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIFF_UNIQ]),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,108,107,106;
                            ((real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (w:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (w:real)
                             (c:real)))
                             (d:real)
                             ==> ((f:real->real) diffl
                                  (f':real->real) (w:real))
                                 (w:real) /\
                                 ((g:real->real) diffl
                                  (g':real->real) (w:real))
                                 (w:real) /\
                                 ~((g':real->real) (w:real) =
                                   (real_of_num:num->real)0))
                            ==> (F:bool) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,108,107,106,109,110;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "w:real")))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,108,107,106,111;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,105;
                        !(z:real).
                            ~((real_lt:real->real->bool) (c:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [112]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:real")),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,104;
                        ~(?(z:real).
                              (real_lt:real->real->bool) (c:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,112;
                        (!(x':real).
                             (real_lt:real->real->bool) (c:real)
                             (x':real) /\
                             (real_lt:real->real->bool) (x':real)
                             (x:real)
                             ==> (g:real->real) differentiable
                                 (x':real)) /\
                        ~(?(z:real).
                              (real_lt:real->real->bool) (c:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [114]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,103,113;
                        (!(x':real).
                             (real_le:real->real->bool) (c:real)
                             (x':real) /\
                             (real_le:real->real->bool) (x':real)
                             (x:real)
                             ==> (g:real->real) contl (x':real)) /\
                        (!(x':real).
                             (real_lt:real->real->bool) (c:real)
                             (x':real) /\
                             (real_lt:real->real->bool) (x':real)
                             (x:real)
                             ==> (g:real->real) differentiable
                                 (x':real)) /\
                        ~(?(z:real).
                              (real_lt:real->real->bool) (c:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [115]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,101,114;
                        ((real_lt:real->real->bool) (c:real) (x:real) /\
                         (g:real->real) (c:real) =
                         (g:real->real) (x:real) /\
                         (!(x':real).
                              (real_le:real->real->bool) (c:real)
                              (x':real) /\
                              (real_le:real->real->bool) (x':real)
                              (x:real)
                              ==> (g:real->real) contl (x':real)) /\
                         (!(x':real).
                              (real_lt:real->real->bool) (c:real)
                              (x':real) /\
                              (real_lt:real->real->bool) (x':real)
                              (x:real)
                              ==> (g:real->real) differentiable
                                  (x':real))
                         ==> (?(z:real).
                                  (real_lt:real->real->bool) (c:real)
                                  (z:real) /\
                                  (real_lt:real->real->bool) (z:real)
                                  (x:real) /\
                                  ((g:real->real) diffl
                                   (real_of_num:num->real)0)
                                  (z:real)))
                        ==> (F:bool) [116]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,115;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "g:real->real"; parse_term "c:real"; parse_term "x:real"]
     ROLLE)),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,100,99,116;
                      (g:real->real) (x:real) =
                      (real_of_num:num->real)0
                      ==> (real_lt:real->real->bool) (x:real) (c:real)
                      ==> (F:bool) [117]
                      proof
                        assume (g:real->real) (x:real) =
                               (real_of_num:num->real)0 [118];
                        assume (real_lt:real->real->bool) (x:real)
                               (c:real) [119];
                        !(x':real).
                            (real_le:real->real->bool) (x:real)
                            (x':real) /\
                            (real_le:real->real->bool) (x':real)
                            (c:real)
                            ==> (g:real->real) contl (x':real) [120]
                        proof
                          let x' be real;
                          (real_le:real->real->bool) (x:real) (x':real) /\
                          ((real_lt:real->real->bool) (x':real)
                           (c:real) \/
                           (x':real) = (c:real))
                          ==> (g:real->real) contl (x':real) [121]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CONTL_LIM;
  DIFF_CONT;
  REAL_LT_TRANS;
  REAL_ARITH
    (parse_term
       "x <= z /\\ z < c /\\ z < c /\\ abs(x - c) < d\n        ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [REAL_LE_LT]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,121;
                        !(x':real).
                            (real_lt:real->real->bool) (x:real)
                            (x':real) /\
                            (real_lt:real->real->bool) (x':real)
                            (c:real)
                            ==> (g:real->real) differentiable (x':real) [122]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [differentiable;
  REAL_LT_TRANS;
  REAL_ARITH
    (parse_term
       "x < z /\\ z < c /\\ abs(x - c) < d\n        ==> &0 < abs(z - c) /\\ abs(z - c) < d")]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118;
                        !(w:real).
                            ~((real_lt:real->real->bool) (x:real)
                              (w:real) /\
                              (real_lt:real->real->bool) (w:real)
                              (c:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (w:real)) [123]
                        proof
                          let w be real;
                          ((g:real->real) diffl
                           (real_of_num:num->real)0)
                          (w:real)
                          ==> (real_lt:real->real->bool) (w:real)
                              (c:real)
                          ==> (real_lt:real->real->bool) (x:real)
                              (w:real)
                          ==> (F:bool) [124]
                          proof
                            assume ((g:real->real) diffl
                                    (real_of_num:num->real)0)
                                   (w:real) [125];
                            assume (real_lt:real->real->bool) (w:real)
                                   (c:real) [126];
                            assume (real_lt:real->real->bool) (x:real)
                                   (w:real) [127];
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (w:real)
                            (c:real))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (w:real)
                            (c:real)))
                            (d:real) [128]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,127,126,125;
                            ((f:real->real) diffl
                             (f':real->real) (w:real))
                            (w:real) /\
                            ((g:real->real) diffl
                             (g':real->real) (w:real))
                            (w:real) /\
                            ~((g':real->real) (w:real) =
                              (real_of_num:num->real)0)
                            ==> (F:bool) [129]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIFF_UNIQ]),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,127,126,125;
                            ((real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (w:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (w:real)
                             (c:real)))
                             (d:real)
                             ==> ((f:real->real) diffl
                                  (f':real->real) (w:real))
                                 (w:real) /\
                                 ((g:real->real) diffl
                                  (g':real->real) (w:real))
                                 (w:real) /\
                                 ~((g':real->real) (w:real) =
                                   (real_of_num:num->real)0))
                            ==> (F:bool) [130]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,127,126,125,128,129;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "w:real")))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,127,126,125,130;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,124;
                        !(z:real).
                            ~((real_lt:real->real->bool) (x:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (c:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [131]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:real")),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,123;
                        ~(?(z:real).
                              (real_lt:real->real->bool) (x:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (c:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [132]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,131;
                        (!(x':real).
                             (real_lt:real->real->bool) (x:real)
                             (x':real) /\
                             (real_lt:real->real->bool) (x':real)
                             (c:real)
                             ==> (g:real->real) differentiable
                                 (x':real)) /\
                        ~(?(z:real).
                              (real_lt:real->real->bool) (x:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (c:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [133]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,122,132;
                        (!(x':real).
                             (real_le:real->real->bool) (x:real)
                             (x':real) /\
                             (real_le:real->real->bool) (x':real)
                             (c:real)
                             ==> (g:real->real) contl (x':real)) /\
                        (!(x':real).
                             (real_lt:real->real->bool) (x:real)
                             (x':real) /\
                             (real_lt:real->real->bool) (x':real)
                             (c:real)
                             ==> (g:real->real) differentiable
                                 (x':real)) /\
                        ~(?(z:real).
                              (real_lt:real->real->bool) (x:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (c:real) /\
                              ((g:real->real) diffl
                               (real_of_num:num->real)0)
                              (z:real)) [134]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,120,133;
                        ((real_lt:real->real->bool) (x:real) (c:real) /\
                         (g:real->real) (x:real) =
                         (g:real->real) (c:real) /\
                         (!(x':real).
                              (real_le:real->real->bool) (x:real)
                              (x':real) /\
                              (real_le:real->real->bool) (x':real)
                              (c:real)
                              ==> (g:real->real) contl (x':real)) /\
                         (!(x':real).
                              (real_lt:real->real->bool) (x:real)
                              (x':real) /\
                              (real_lt:real->real->bool) (x':real)
                              (c:real)
                              ==> (g:real->real) differentiable
                                  (x':real))
                         ==> (?(z:real).
                                  (real_lt:real->real->bool) (x:real)
                                  (z:real) /\
                                  (real_lt:real->real->bool) (z:real)
                                  (c:real) /\
                                  ((g:real->real) diffl
                                   (real_of_num:num->real)0)
                                  (z:real)))
                        ==> (F:bool) [135]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC]),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,134;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "g:real->real"; parse_term "x:real"; parse_term "c:real"]
     ROLLE)),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,119,118,135;
                      (real_lt:real->real->bool) (c:real) (x:real) \/
                      (real_lt:real->real->bool) (x:real) (c:real)
                      ==> ~((g:real->real) (x:real) =
                            (real_of_num:num->real)0) [136]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,98,117;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (c:real)))
                      ==> ~((g:real->real) (x:real) =
                            (real_of_num:num->real)0) [137]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_ARITH (parse_term "&0 < abs(x - c) ==> c < x \\/ x < c"))))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,136;
                      ~((g:real->real) (x:real) =
                        (real_of_num:num->real)0) [138]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "&0 < abs(x - c)"))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,137;
                      ~((g':real->real) (z:real) =
                        (real_of_num:num->real)0) /\
                      ~((g:real->real) (x:real) =
                        (real_of_num:num->real)0) [139]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,97,138;
                      ~((g':real->real) (z:real) =
                        (real_of_num:num->real)0) /\
                      ~((g:real->real) (x:real) =
                        (real_of_num:num->real)0) /\
                      (real_mul:real->real->real)
                      ((f:real->real) (x:real))
                      ((g':real->real) (z:real)) =
                      (real_mul:real->real->real)
                      ((f':real->real) (z:real))
                      ((g:real->real) (x:real)) [140]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,139;
                      (real_div:real->real->real)
                      ((f':real->real) (z:real))
                      ((g':real->real) (z:real)) =
                      (real_div:real->real->real)
                      ((f:real->real) (x:real))
                      ((g:real->real) (x:real)) [141]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term
        "~(gz = &0) /\\ ~(gx = &0) /\\ fx * gz = fz * gx ==> fz / gz = fx / gx"))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,140;
                      (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((f':real->real) (z:real))
                       ((g':real->real) (z:real)))
                      (L:real)))
                      (e:real)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((f:real->real) (x:real))
                           ((g:real->real) (x:real)))
                          (L:real)))
                          (e:real) [142]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x = y ==> abs(x - l) < e ==> abs(y - l) < e"))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,141;
                      ((real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (z:real) (c:real))) /\
                       (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (z:real) (c:real)))
                       (r:real)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((f':real->real) (z:real))
                            ((g':real->real) (z:real)))
                           (L:real)))
                           (e:real))
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((f:real->real) (x:real))
                           ((g:real->real) (x:real)))
                          (L:real)))
                          (e:real) [143]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,96,142;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:real")))),9,8,7,6,5,4,78,81,86,85,84,90,89,95,94,93,143;
                    (?(z:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (z:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (z:real)
                         (c:real)))
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_mul:real->real->real)
                         ((f:real->real) (x:real))
                         ((g':real->real) (z:real)) =
                         (real_mul:real->real->real)
                         ((f':real->real) (z:real))
                         ((g:real->real) (x:real)))
                    ==> (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (r:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((f':real->real) (x:real))
                                  ((g':real->real) (x:real)))
                                 (L:real)))
                                 (e:real))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f:real->real) (x:real))
                         ((g:real->real) (x:real)))
                        (L:real)))
                        (e:real) [144]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:real") STRIP_ASSUME_TAC)),9,8,7,6,5,4,78,81,86,85,84,90,89,92;
                    ((real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (c:real))) /\
                     (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (c:real)))
                     (d:real)
                     ==> (?(z:real).
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (z:real)
                              (c:real))) /\
                              (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (z:real)
                              (c:real)))
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (x:real)
                              (c:real))) /\
                              (real_mul:real->real->real)
                              ((f:real->real) (x:real))
                              ((g':real->real) (z:real)) =
                              (real_mul:real->real->real)
                              ((f':real->real) (z:real))
                              ((g:real->real) (x:real))))
                    ==> (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (r:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((f':real->real) (x:real))
                                  ((g':real->real) (x:real)))
                                 (L:real)))
                                 (e:real))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f:real->real) (x:real))
                         ((g:real->real) (x:real)))
                        (L:real)))
                        (e:real) [145]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,78,81,86,85,84,90,89,91,144;
                    (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real)))
                         (r:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_div:real->real->real)
                               ((f':real->real) (x:real))
                              ((g':real->real) (x:real)))
                             (L:real)))
                             (e:real))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f:real->real) (x:real))
                         ((g:real->real) (x:real)))
                        (L:real)))
                        (e:real) [146]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "x:real")))),9,8,7,6,5,4,75,78,81,86,85,84,90,89,145;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x. &0 < abs(x - c) /\\ abs(x - c) < r ==> abs(f' x / g' x - L) < e")),9,8,7,6,5,4,75,78,81,80,86,85,84,90,89,146;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,75,78,81,80,86,85,84,88;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,75,78,81,80,86,85,84,87;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (STRIP_TAC),9,8,7,6,5,4,75,78,81,80,83;
            !(e':real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e':real) /\
                (real_lt:real->real->bool) (e':real) (d:real) /\
                (real_lt:real->real->bool) (e':real) (r:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e':real) /\
                    (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real)))
                         (e':real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_div:real->real->real)
                               ((f:real->real) (x:real))
                              ((g:real->real) (x:real)))
                             (L:real)))
                             (e:real)) [147]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:real")),9,8,7,6,5,4,75,78,81,80,82;
            (?(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real) /\
                 (real_lt:real->real->bool) (e:real) (d:real) /\
                 (real_lt:real->real->bool) (e:real) (r:real))
            ==> (?(d:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d:real) /\
                     (!(x:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (c:real))) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (c:real)))
                          (d:real)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_div:real->real->real)
                                ((f:real->real) (x:real))
                               ((g:real->real) (x:real)))
                              (L:real)))
                              (e:real))) [148]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),9,8,7,6,5,4,75,78,81,80,147;
            ((real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r:real)
             ==> (?(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real) /\
                      (real_lt:real->real->bool) (e:real) (d:real) /\
                      (real_lt:real->real->bool) (e:real) (r:real)))
            ==> (?(d:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d:real) /\
                     (!(x:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (c:real))) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (c:real)))
                          (d:real)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_div:real->real->real)
                                ((f:real->real) (x:real))
                               ((g:real->real) (x:real)))
                              (L:real)))
                              (e:real))) [149]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,75,78,81,80,148;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "d:real"; parse_term "r:real"] REAL_DOWN2)),9,8,7,6,5,4,75,78,81,80,149;
          (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real))) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (c:real)))
                    (d:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f':real->real) (x:real))
                         ((g':real->real) (x:real)))
                        (L:real)))
                        (e:real)))
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real))) [150]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:real") STRIP_ASSUME_TAC)),9,8,7,6,5,4,75,78,79;
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (?(d:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (d:real) /\
                    (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real)))
                         (d:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_div:real->real->real)
                               ((f':real->real) (x:real))
                              ((g':real->real) (x:real)))
                             (L:real)))
                             (e:real))))
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real))) [151]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,75,78,150;
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(d:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (d:real) /\
                        (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (d:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((f':real->real) (x:real))
                                  ((g':real->real) (x:real)))
                                 (L:real)))
                                 (e:real))))
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real))) [152]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e:real")))),9,8,7,6,5,4,75,78,151;
          ((\(x:real).
                (real_div:real->real->real) ((f':real->real) (x:real))
                ((g':real->real) (x:real))) tends_real_real
           (L:real))
          (c:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:real->real) (x:real))
                             ((g:real->real) (x:real)))
                            (L:real)))
                            (e:real))) [153]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [LIM]),9,8,7,6,5,4,75,78,152;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (UNDISCH_TAC (parse_term "((\\x. f' x / g' x) --> L) c")),9,8,7,6,5,4,3,75,78,153;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"] 1 (DISCH_TAC),9,8,7,6,5,4,3,75,77;
      ((\(x:real).
            (real_div:real->real->real) ((f:real->real) (x:real))
            ((g:real->real) (x:real))) tends_real_real
       (L:real))
      (c:real) [154]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [LIM]),9,8,7,6,5,4,3,75,76;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"] 1 (ALL_TAC),9,8,7,6,5,4,3,75,154;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. &0 < abs(x - c) /\\ abs(x - c) < d\n        ==> ?z. &0 < abs(z - c) /\\ abs(z - c) < abs(x - c) /\\\n                f(x) * g'(z) = f'(z) * g(x)")
  (LABEL_TAC "*")),9,8,7,6,5,4,3,10,74;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now generalize by continuity extension.                                   *)
(* ------------------------------------------------------------------------- *)

let LHOPITAL = Miz3_inline.prove
 (`!f g f' g' c L d.
        &0 < d /\
        (!x. &0 < abs(x - c) /\ abs(x - c) < d
             ==> (f diffl f'(x)) x /\ (g diffl g'(x)) x /\ ~(g'(x) = &0)) /\
        (f --> &0) c /\ (g --> &0) c /\ ((\x. f'(x) / g'(x)) --> L) c
        ==> ((\x. f(x) / g(x)) --> L) c`,
  ("@binding:100/lhopital.ml:176:4:LHOPITAL:0", {miz|!(f:real->real) (g:real->real) (f':real->real) (g':real->real) 
    (c:real) (L:real) (d:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
    (!(x:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real))) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (x:real) (c:real)))
         (d:real)
         ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real) /\
             ((g:real->real) diffl (g':real->real) (x:real)) (x:real) /\
             ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
    ((f:real->real) tends_real_real (real_of_num:num->real)0) (c:real) /\
    ((g:real->real) tends_real_real (real_of_num:num->real)0) (c:real) /\
    ((\(x:real).
          (real_div:real->real->real) ((f':real->real) (x:real))
          ((g':real->real) (x:real))) tends_real_real
     (L:real))
    (c:real)
    ==> ((\(x:real).
              (real_div:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real))) tends_real_real
         (L:real))
        (c:real) [1]
proof
  !(d:real) (L:real) (c:real) (f':real->real) (g':real->real) 
      (f:real->real) (g:real->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
      (!(x:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (c:real))) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (c:real)))
           (d:real)
           ==> ((f:real->real) diffl (f':real->real) (x:real)) (x:real) /\
               ((g:real->real) diffl (g':real->real) (x:real)) (x:real) /\
               ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
      ((f:real->real) tends_real_real (real_of_num:num->real)0)
      (c:real) /\
      ((g:real->real) tends_real_real (real_of_num:num->real)0)
      (c:real) /\
      ((\(x:real).
            (real_div:real->real->real) ((f':real->real) (x:real))
            ((g':real->real) (x:real))) tends_real_real
       (L:real))
      (c:real)
      ==> ((\(x:real).
                (real_div:real->real->real) ((f:real->real) (x:real))
                ((g:real->real) (x:real))) tends_real_real
           (L:real))
          (c:real) [2]
  proof
    let d L c be real;
    let f' g' f g be real->real;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
     (!(x:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real)))
          (d:real)
          ==> ((\(h:real).
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     (if (real_add:real->real->real) (x:real) (h:real) =
                         (c:real)
                      then (real_of_num:num->real)0
                      else (f:real->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real)))
                    (if (x:real) = (c:real)
                     then (real_of_num:num->real)0
                     else (f:real->real) (x:real)))
                    (h:real)) tends_real_real
               (f':real->real) (x:real))
              ((real_of_num:num->real)0) /\
              ((\(h:real).
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     (if (real_add:real->real->real) (x:real) (h:real) =
                         (c:real)
                      then (real_of_num:num->real)0
                      else (g:real->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real)))
                    (if (x:real) = (c:real)
                     then (real_of_num:num->real)0
                     else (g:real->real) (x:real)))
                    (h:real)) tends_real_real
               (g':real->real) (x:real))
              ((real_of_num:num->real)0) /\
              ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((f:real->real) (x:real))
                            ((real_of_num:num->real)0)))
                            (e:real)))) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((g:real->real) (x:real))
                            ((real_of_num:num->real)0)))
                            (e:real)))) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f':real->real) (x:real))
                             ((g':real->real) (x:real)))
                            (L:real)))
                            (e:real))))
     ==> (!(e:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_div:real->real->real)
                                  ((f:real->real) (x:real))
                                 ((g:real->real) (x:real)))
                                (L:real)))
                                (e:real)))))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real)))
             (d:real)
             ==> ((\(h:real).
                       (real_div:real->real->real)
                       ((real_sub:real->real->real)
                        ((f:real->real)
                        ((real_add:real->real->real) (x:real) (h:real)))
                       ((f:real->real) (x:real)))
                       (h:real)) tends_real_real
                  (f':real->real) (x:real))
                 ((real_of_num:num->real)0) /\
                 ((\(h:real).
                       (real_div:real->real->real)
                       ((real_sub:real->real->real)
                        ((g:real->real)
                        ((real_add:real->real->real) (x:real) (h:real)))
                       ((g:real->real) (x:real)))
                       (h:real)) tends_real_real
                  (g':real->real) (x:real))
                 ((real_of_num:num->real)0) /\
                 ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((f:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((g:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((f':real->real) (x:real))
                                ((g':real->real) (x:real)))
                               (L:real)))
                               (e:real))))
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((f:real->real) (x:real))
                                ((g:real->real) (x:real)))
                               (L:real)))
                               (e:real)))) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(x:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real))) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real)))
                  (d:real)
                  ==> ((\(h:real).
                            (real_div:real->real->real)
                            ((real_sub:real->real->real)
                             (if (real_add:real->real->real) (x:real)
                                 (h:real) =
                                 (c:real)
                              then (real_of_num:num->real)0
                              else (f:real->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (h:real)))
                            (if (x:real) = (c:real)
                             then (real_of_num:num->real)0
                             else (f:real->real) (x:real)))
                            (h:real)) tends_real_real
                       (f':real->real) (x:real))
                      ((real_of_num:num->real)0) /\
                      ((\(h:real).
                            (real_div:real->real->real)
                            ((real_sub:real->real->real)
                             (if (real_add:real->real->real) (x:real)
                                 (h:real) =
                                 (c:real)
                              then (real_of_num:num->real)0
                              else (g:real->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (h:real)))
                            (if (x:real) = (c:real)
                             then (real_of_num:num->real)0
                             else (g:real->real) (x:real)))
                            (h:real)) tends_real_real
                       (g':real->real) (x:real))
                      ((real_of_num:num->real)0) /\
                      ~((g':real->real) (x:real) =
                        (real_of_num:num->real)0)) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(d:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (d:real) /\
                           (!(x:real).
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real))) /\
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real)))
                                (d:real)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((f:real->real) (x:real))
                                    ((real_of_num:num->real)0)))
                                    (e:real)))) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(d:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (d:real) /\
                           (!(x:real).
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real))) /\
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real)))
                                (d:real)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((g:real->real) (x:real))
                                    ((real_of_num:num->real)0)))
                                    (e:real)))) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(d:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (d:real) /\
                           (!(x:real).
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real))) /\
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (c:real)))
                                (d:real)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((real_div:real->real->real)
                                      ((f':real->real) (x:real))
                                     ((g':real->real) (x:real)))
                                    (L:real)))
                                    (e:real))))
             ==> (!(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real)
                      ==> (?(d:real).
                               (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (d:real) /\
                               (!(x:real).
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (c:real))) /\
                                    (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (c:real)))
                                    (d:real)
                                    ==> (real_lt:real->real->bool)
                                        ((real_abs:real->real)
                                        ((real_sub:real->real->real)
                                         ((real_div:real->real->real)
                                          ((f:real->real) (x:real))
                                         ((g:real->real) (x:real)))
                                        (L:real)))
                                        (e:real)))) [4];
      (!(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (?(d:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (d:real) /\
                    (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (c:real)))
                         (d:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_div:real->real->real)
                               ((f':real->real) (x:real))
                              ((g':real->real) (x:real)))
                             (L:real)))
                             (e:real))))
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(d:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (d:real) /\
                        (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (d:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((g:real->real) (x:real))
                                 ((real_of_num:num->real)0)))
                                 (e:real))))
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(d:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (d:real) /\
                        (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (d:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((f:real->real) (x:real))
                                 ((real_of_num:num->real)0)))
                                 (e:real))))
      ==> (!(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (c:real)))
               (d:real)
               ==> ((\(h:real).
                         (real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((f:real->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real)))
                         ((f:real->real) (x:real)))
                         (h:real)) tends_real_real
                    (f':real->real) (x:real))
                   ((real_of_num:num->real)0) /\
                   ((\(h:real).
                         (real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((g:real->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real)))
                         ((g:real->real) (x:real)))
                         (h:real)) tends_real_real
                    (g':real->real) (x:real))
                   ((real_of_num:num->real)0) /\
                   ~((g':real->real) (x:real) =
                     (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real)
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(d:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (d:real) /\
                        (!(x:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real))) /\
                             (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (x:real)
                             (c:real)))
                             (d:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((f:real->real) (x:real))
                                  ((g:real->real) (x:real)))
                                 (L:real)))
                                 (e:real)))) [5]
      proof
        assume !(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((real_div:real->real->real)
                                       ((f':real->real) (x:real))
                                      ((g':real->real) (x:real)))
                                     (L:real)))
                                     (e:real))) [6];
        assume !(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((g:real->real) (x:real))
                                     ((real_of_num:num->real)0)))
                                     (e:real))) [7];
        assume !(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (c:real)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((f:real->real) (x:real))
                                     ((real_of_num:num->real)0)))
                                     (e:real))) [8];
        assume !(x:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real))) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   (d:real)
                   ==> ((\(h:real).
                             (real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((f:real->real)
                              ((real_add:real->real->real) (x:real)
                              (h:real)))
                             ((f:real->real) (x:real)))
                             (h:real)) tends_real_real
                        (f':real->real) (x:real))
                       ((real_of_num:num->real)0) /\
                       ((\(h:real).
                             (real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((g:real->real)
                              ((real_add:real->real->real) (x:real)
                              (h:real)))
                             ((g:real->real) (x:real)))
                             (h:real)) tends_real_real
                        (g':real->real) (x:real))
                       ((real_of_num:num->real)0) /\
                       ~((g':real->real) (x:real) =
                         (real_of_num:num->real)0) [9];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) [10];
        !(x:real).
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (c:real)))
            (d:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real)))
            ==> ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (f:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (f:real->real) (x:real)))
                      (h:real)) tends_real_real
                 (f':real->real) (x:real))
                ((real_of_num:num->real)0) [11]
        proof
          let x be real;
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real)))
                 (d:real) [12];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) [13];
          !(e:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x':real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_sub:real->real->real)
                                    (if (real_add:real->real->real)
                                        (x:real)
                                        (x':real) =
                                        (c:real)
                                     then (real_of_num:num->real)0
                                     else (f:real->real)
                                          ((real_add:real->real->real)
                                           (x:real)
                                          (x':real)))
                                   ((f:real->real) (x:real)))
                                  (x':real))
                                 ((real_div:real->real->real)
                                  ((real_sub:real->real->real)
                                   ((f:real->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real)))
                                  ((f:real->real) (x:real)))
                                 (x':real)))
                                ((real_of_num:num->real)0)))
                                (e:real))) [14]
          proof
            let e be real;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real)
            ==> (?(d:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d:real) /\
                     (!(x':real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          ((real_of_num:num->real)0))) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          ((real_of_num:num->real)0)))
                          (d:real)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((real_sub:real->real->real)
                                  (if (real_add:real->real->real)
                                      (x:real)
                                      (x':real) =
                                      (c:real)
                                   then (real_of_num:num->real)0
                                   else (f:real->real)
                                        ((real_add:real->real->real)
                                         (x:real)
                                        (x':real)))
                                 ((f:real->real) (x:real)))
                                (x':real))
                               ((real_div:real->real->real)
                                ((real_sub:real->real->real)
                                 ((f:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real)))
                                ((f:real->real) (x:real)))
                               (x':real)))
                              ((real_of_num:num->real)0)))
                              (e:real))) [15]
            proof
              assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                     (e:real) [16];
              !(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (x':real)) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (x':real))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((f:real->real)
                         ((real_add:real->real->real) (x:real)
                         (x':real)))
                        ((f:real->real) (x:real)))
                       (x':real))
                      ((real_div:real->real->real)
                       ((real_sub:real->real->real)
                        ((f:real->real)
                        ((real_add:real->real->real) (x:real)
                        (x':real)))
                       ((f:real->real) (x:real)))
                      (x':real))))
                      (e:real) [17]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_SUB_REFL; REAL_ABS_NUM]),10,9,8,7,6,13,12,16;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real) (x':real)) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real) (x':real))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          (if (real_add:real->real->real) (x:real)
                              (x':real) =
                              (c:real)
                           then (real_of_num:num->real)0
                           else (f:real->real)
                                ((real_add:real->real->real) (x:real)
                                (x':real)))
                         ((f:real->real) (x:real)))
                        (x':real))
                       ((real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((f:real->real)
                         ((real_add:real->real->real) (x:real)
                         (x':real)))
                        ((f:real->real) (x:real)))
                       (x':real))))
                       (e:real)) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ARITH
     (parse_term
        "&0 < abs(x - c) /\\ &0 < abs z /\\ abs z < abs(x - c) ==> ~(x + z = c)")]),10,9,8,7,6,13,12,16,17;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real)
                   ((real_of_num:num->real)0))) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real)
                   ((real_of_num:num->real)0)))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           (if (real_add:real->real->real) (x:real)
                               (x':real) =
                               (c:real)
                            then (real_of_num:num->real)0
                            else (f:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real)))
                          ((f:real->real) (x:real)))
                         (x':real))
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((f:real->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real)))
                         ((f:real->real) (x:real)))
                        (x':real)))
                       ((real_of_num:num->real)0)))
                       (e:real)) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RZERO]),10,9,8,7,6,13,12,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x - c)")),10,9,8,7,6,13,12,16,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,7,6,13,12,15;
          ((\(x':real).
                (real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  (if (real_add:real->real->real) (x:real) (x':real) =
                      (c:real)
                   then (real_of_num:num->real)0
                   else (f:real->real)
                        ((real_add:real->real->real) (x:real)
                        (x':real)))
                 ((f:real->real) (x:real)))
                (x':real))
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((f:real->real)
                  ((real_add:real->real->real) (x:real) (x':real)))
                 ((f:real->real) (x:real)))
                (x':real))) tends_real_real
           (real_of_num:num->real)0)
          ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIM]),10,9,8,7,6,13,12,14;
          ((\(x':real).
                (real_sub:real->real->real)
                ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (f:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (f:real->real) (x:real)))
                      (h:real))
                (x':real))
                ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((f:real->real)
                       ((real_add:real->real->real) (x:real) (h:real)))
                      ((f:real->real) (x:real)))
                      (h:real))
                (x':real))) tends_real_real
           (real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((f:real->real)
                 ((real_add:real->real->real) (x:real) (h:real)))
                ((f:real->real) (x:real)))
                (h:real)) tends_real_real
           (f':real->real) (x:real))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "&0 < abs(x - c) ==> ~(x = c)")])),10,9,8,7,6,13,12,20;
          ?(g:real->real).
              ((\(x':real).
                    (real_sub:real->real->real)
                    ((\(h:real).
                          (real_div:real->real->real)
                          ((real_sub:real->real->real)
                           (if (real_add:real->real->real) (x:real)
                               (h:real) =
                               (c:real)
                            then (real_of_num:num->real)0
                            else (f:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (h:real)))
                          (if (x:real) = (c:real)
                           then (real_of_num:num->real)0
                           else (f:real->real) (x:real)))
                          (h:real))
                    (x':real))
                    ((g:real->real) (x':real))) tends_real_real
               (real_of_num:num->real)0)
              ((real_of_num:num->real)0) /\
              ((g:real->real) tends_real_real (f':real->real) (x:real))
              ((real_of_num:num->real)0) [22]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\h. (f(x + h) - f x) / h"))),10,9,8,7,6,13,12,21;
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 (if (real_add:real->real->real) (x:real) (h:real) =
                     (c:real)
                  then (real_of_num:num->real)0
                  else (f:real->real)
                       ((real_add:real->real->real) (x:real) (h:real)))
                (if (x:real) = (c:real)
                 then (real_of_num:num->real)0
                 else (f:real->real) (x:real)))
                (h:real)) tends_real_real
           (f':real->real) (x:real))
          ((real_of_num:num->real)0) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LIM_TRANSFORM),10,9,8,7,6,13,12,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [diffl]),10,9,8,7,6,13,12,23;
        !(x:real).
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (c:real)))
            (d:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real)))
            ==> ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (g:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (g:real->real) (x:real)))
                      (h:real)) tends_real_real
                 (g':real->real) (x:real))
                ((real_of_num:num->real)0) [24]
        proof
          let x be real;
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real)))
                 (d:real) [25];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) [26];
          !(e:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x':real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_sub:real->real->real)
                                    (if (real_add:real->real->real)
                                        (x:real)
                                        (x':real) =
                                        (c:real)
                                     then (real_of_num:num->real)0
                                     else (g:real->real)
                                          ((real_add:real->real->real)
                                           (x:real)
                                          (x':real)))
                                   ((g:real->real) (x:real)))
                                  (x':real))
                                 ((real_div:real->real->real)
                                  ((real_sub:real->real->real)
                                   ((g:real->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real)))
                                  ((g:real->real) (x:real)))
                                 (x':real)))
                                ((real_of_num:num->real)0)))
                                (e:real))) [27]
          proof
            let e be real;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real)
            ==> (?(d:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d:real) /\
                     (!(x':real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          ((real_of_num:num->real)0))) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x':real)
                          ((real_of_num:num->real)0)))
                          (d:real)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((real_sub:real->real->real)
                                  (if (real_add:real->real->real)
                                      (x:real)
                                      (x':real) =
                                      (c:real)
                                   then (real_of_num:num->real)0
                                   else (g:real->real)
                                        ((real_add:real->real->real)
                                         (x:real)
                                        (x':real)))
                                 ((g:real->real) (x:real)))
                                (x':real))
                               ((real_div:real->real->real)
                                ((real_sub:real->real->real)
                                 ((g:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real)))
                                ((g:real->real) (x:real)))
                               (x':real)))
                              ((real_of_num:num->real)0)))
                              (e:real))) [28]
            proof
              assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                     (e:real) [29];
              !(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (x':real)) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (x':real))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real) (c:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((g:real->real)
                         ((real_add:real->real->real) (x:real)
                         (x':real)))
                        ((g:real->real) (x:real)))
                       (x':real))
                      ((real_div:real->real->real)
                       ((real_sub:real->real->real)
                        ((g:real->real)
                        ((real_add:real->real->real) (x:real)
                        (x':real)))
                       ((g:real->real) (x:real)))
                      (x':real))))
                      (e:real) [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_SUB_REFL; REAL_ABS_NUM]),10,9,8,7,6,26,25,29;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real) (x':real)) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real) (x':real))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          (if (real_add:real->real->real) (x:real)
                              (x':real) =
                              (c:real)
                           then (real_of_num:num->real)0
                           else (g:real->real)
                                ((real_add:real->real->real) (x:real)
                                (x':real)))
                         ((g:real->real) (x:real)))
                        (x':real))
                       ((real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((g:real->real)
                         ((real_add:real->real->real) (x:real)
                         (x':real)))
                        ((g:real->real) (x:real)))
                       (x':real))))
                       (e:real)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ARITH
     (parse_term
        "&0 < abs(x - c) /\\ &0 < abs z /\\ abs z < abs(x - c) ==> ~(x + z = c)")]),10,9,8,7,6,26,25,29,30;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (c:real))) /\
              (!(x':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real)
                   ((real_of_num:num->real)0))) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x':real)
                   ((real_of_num:num->real)0)))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (x:real) (c:real)))
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           (if (real_add:real->real->real) (x:real)
                               (x':real) =
                               (c:real)
                            then (real_of_num:num->real)0
                            else (g:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real)))
                          ((g:real->real) (x:real)))
                         (x':real))
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((g:real->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real)))
                         ((g:real->real) (x:real)))
                        (x':real)))
                       ((real_of_num:num->real)0)))
                       (e:real)) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RZERO]),10,9,8,7,6,26,25,29,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x - c)")),10,9,8,7,6,26,25,29,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,7,6,26,25,28;
          ((\(x':real).
                (real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  (if (real_add:real->real->real) (x:real) (x':real) =
                      (c:real)
                   then (real_of_num:num->real)0
                   else (g:real->real)
                        ((real_add:real->real->real) (x:real)
                        (x':real)))
                 ((g:real->real) (x:real)))
                (x':real))
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((g:real->real)
                  ((real_add:real->real->real) (x:real) (x':real)))
                 ((g:real->real) (x:real)))
                (x':real))) tends_real_real
           (real_of_num:num->real)0)
          ((real_of_num:num->real)0) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIM]),10,9,8,7,6,26,25,27;
          ((\(x':real).
                (real_sub:real->real->real)
                ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (g:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (g:real->real) (x:real)))
                      (h:real))
                (x':real))
                ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((g:real->real)
                       ((real_add:real->real->real) (x:real) (h:real)))
                      ((g:real->real) (x:real)))
                      (h:real))
                (x':real))) tends_real_real
           (real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((g:real->real)
                 ((real_add:real->real->real) (x:real) (h:real)))
                ((g:real->real) (x:real)))
                (h:real)) tends_real_real
           (g':real->real) (x:real))
          ((real_of_num:num->real)0) [34]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "&0 < abs(x - c) ==> ~(x = c)")])),10,9,8,7,6,26,25,33;
          ?(g'':real->real).
              ((\(x':real).
                    (real_sub:real->real->real)
                    ((\(h:real).
                          (real_div:real->real->real)
                          ((real_sub:real->real->real)
                           (if (real_add:real->real->real) (x:real)
                               (h:real) =
                               (c:real)
                            then (real_of_num:num->real)0
                            else (g:real->real)
                                 ((real_add:real->real->real) (x:real)
                                 (h:real)))
                          (if (x:real) = (c:real)
                           then (real_of_num:num->real)0
                           else (g:real->real) (x:real)))
                          (h:real))
                    (x':real))
                    ((g'':real->real) (x':real))) tends_real_real
               (real_of_num:num->real)0)
              ((real_of_num:num->real)0) /\
              ((g'':real->real) tends_real_real
               (g':real->real) (x:real))
              ((real_of_num:num->real)0) [35]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\h. (g(x + h) - g x) / h"))),10,9,8,7,6,26,25,34;
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 (if (real_add:real->real->real) (x:real) (h:real) =
                     (c:real)
                  then (real_of_num:num->real)0
                  else (g:real->real)
                       ((real_add:real->real->real) (x:real) (h:real)))
                (if (x:real) = (c:real)
                 then (real_of_num:num->real)0
                 else (g:real->real) (x:real)))
                (h:real)) tends_real_real
           (g':real->real) (x:real))
          ((real_of_num:num->real)0) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LIM_TRANSFORM),10,9,8,7,6,26,25,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [diffl]),10,9,8,7,6,26,25,36;
        !(x:real).
            (g':real->real) (x:real) = (real_of_num:num->real)0
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real)))
                (d:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (c:real)))
            ==> (F:bool) [37]
        proof
          let x be real;
          assume (g':real->real) (x:real) = (real_of_num:num->real)0 [38];
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real)))
                 (d:real) [39];
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (c:real))) [40];
          (F:bool) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,9,8,7,6,40,39,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [diffl]),10,9,8,7,6,40,39,38,41;
        !(x:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (c:real))) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real) (c:real)))
            (d:real)
            ==> ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (f:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (f:real->real) (x:real)))
                      (h:real)) tends_real_real
                 (f':real->real) (x:real))
                ((real_of_num:num->real)0) /\
                ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       (if (real_add:real->real->real) (x:real)
                           (h:real) =
                           (c:real)
                        then (real_of_num:num->real)0
                        else (g:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                      (if (x:real) = (c:real)
                       then (real_of_num:num->real)0
                       else (g:real->real) (x:real)))
                      (h:real)) tends_real_real
                 (g':real->real) (x:real))
                ((real_of_num:num->real)0) /\
                ~((g':real->real) (x:real) = (real_of_num:num->real)0) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),10,9,8,7,6,11,24,37;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real)))
             (d:real)
             ==> ((\(h:real).
                       (real_div:real->real->real)
                       ((real_sub:real->real->real)
                        (if (real_add:real->real->real) (x:real)
                            (h:real) =
                            (c:real)
                         then (real_of_num:num->real)0
                         else (f:real->real)
                              ((real_add:real->real->real) (x:real)
                              (h:real)))
                       (if (x:real) = (c:real)
                        then (real_of_num:num->real)0
                        else (f:real->real) (x:real)))
                       (h:real)) tends_real_real
                  (f':real->real) (x:real))
                 ((real_of_num:num->real)0) /\
                 ((\(h:real).
                       (real_div:real->real->real)
                       ((real_sub:real->real->real)
                        (if (real_add:real->real->real) (x:real)
                            (h:real) =
                            (c:real)
                         then (real_of_num:num->real)0
                         else (g:real->real)
                              ((real_add:real->real->real) (x:real)
                              (h:real)))
                       (if (x:real) = (c:real)
                        then (real_of_num:num->real)0
                        else (g:real->real) (x:real)))
                       (h:real)) tends_real_real
                  (g':real->real) (x:real))
                 ((real_of_num:num->real)0) /\
                 ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((f:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((g:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((f':real->real) (x:real))
                                ((g':real->real) (x:real)))
                               (L:real)))
                               (e:real)))) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,7,6,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,10,9,8,7,6,43;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
     (!(x:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real)))
          (d:real)
          ==> ((\(x:real).
                    if (x:real) = (c:real)
                    then (real_of_num:num->real)0
                    else (f:real->real) (x:real)) diffl
               (f':real->real) (x:real))
              (x:real) /\
              ((\(x:real).
                    if (x:real) = (c:real)
                    then (real_of_num:num->real)0
                    else (g:real->real) (x:real)) diffl
               (g':real->real) (x:real))
              (x:real) /\
              ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((f:real->real) (x:real))
                            ((real_of_num:num->real)0)))
                            (e:real)))) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((g:real->real) (x:real))
                            ((real_of_num:num->real)0)))
                            (e:real)))) /\
     (!(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (c:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f':real->real) (x:real))
                             ((g':real->real) (x:real)))
                            (L:real)))
                            (e:real))))
     ==> (!(e:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (c:real)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_div:real->real->real)
                                  ((f:real->real) (x:real))
                                 ((g:real->real) (x:real)))
                                (L:real)))
                                (e:real)))))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real) /\
                 ((g:real->real) diffl (g':real->real) (x:real))
                 (x:real) /\
                 ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((f:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((g:real->real) (x:real))
                               ((real_of_num:num->real)0)))
                               (e:real)))) /\
        (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((f':real->real) (x:real))
                                ((g':real->real) (x:real)))
                               (L:real)))
                               (e:real))))
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (c:real)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((f:real->real) (x:real))
                                ((g:real->real) (x:real)))
                               (L:real)))
                               (e:real)))) [44]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [diffl]),3;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
     (!(x:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (c:real)))
          (d:real)
          ==> ((\(x:real).
                    if (x:real) = (c:real)
                    then (real_of_num:num->real)0
                    else (f:real->real) (x:real)) diffl
               (f':real->real) (x:real))
              (x:real) /\
              ((\(x:real).
                    if (x:real) = (c:real)
                    then (real_of_num:num->real)0
                    else (g:real->real) (x:real)) diffl
               (g':real->real) (x:real))
              (x:real) /\
              ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
     (\(x:real).
          if (x:real) = (c:real)
          then (real_of_num:num->real)0
          else (f:real->real) (x:real))
     (c:real) =
     (real_of_num:num->real)0 /\
     (\(x:real).
          if (x:real) = (c:real)
          then (real_of_num:num->real)0
          else (g:real->real) (x:real))
     (c:real) =
     (real_of_num:num->real)0 /\
     ((\(x:real).
           if (x:real) = (c:real)
           then (real_of_num:num->real)0
           else (f:real->real) (x:real)) tends_real_real
      (real_of_num:num->real)0)
     (c:real) /\
     ((\(x:real).
           if (x:real) = (c:real)
           then (real_of_num:num->real)0
           else (g:real->real) (x:real)) tends_real_real
      (real_of_num:num->real)0)
     (c:real) /\
     ((\(x:real).
           (real_div:real->real->real) ((f':real->real) (x:real))
           ((g':real->real) (x:real))) tends_real_real
      (L:real))
     (c:real)
     ==> ((\(x:real).
               (real_div:real->real->real)
               ((\(x:real).
                     if (x:real) = (c:real)
                     then (real_of_num:num->real)0
                     else (f:real->real) (x:real))
               (x:real))
               ((\(x:real).
                     if (x:real) = (c:real)
                     then (real_of_num:num->real)0
                     else (g:real->real) (x:real))
               (x:real))) tends_real_real
          (L:real))
         (c:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (c:real)))
             (d:real)
             ==> ((f:real->real) diffl (f':real->real) (x:real))
                 (x:real) /\
                 ((g:real->real) diffl (g':real->real) (x:real))
                 (x:real) /\
                 ~((g':real->real) (x:real) = (real_of_num:num->real)0)) /\
        ((f:real->real) tends_real_real (real_of_num:num->real)0)
        (c:real) /\
        ((g:real->real) tends_real_real (real_of_num:num->real)0)
        (c:real) /\
        ((\(x:real).
              (real_div:real->real->real) ((f':real->real) (x:real))
              ((g':real->real) (x:real))) tends_real_real
         (L:real))
        (c:real)
    ==> ((\(x:real).
              (real_div:real->real->real) ((f:real->real) (x:real))
              ((g:real->real) (x:real))) tends_real_real
         (L:real))
        (c:real) [45]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LIM; REAL_ARITH (parse_term "&0 < abs(x - c) ==> ~(x = c)")])),44;
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term "\\x:real. if x = c then &0 else f(x)";
     parse_term "\\x:real. if x = c then &0 else g(x)";
     parse_term "f':real->real";
     parse_term "g':real->real";
     parse_term "c:real";
     parse_term "L:real";
     parse_term "d:real"] LHOPITAL_WEAK)),45;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;
