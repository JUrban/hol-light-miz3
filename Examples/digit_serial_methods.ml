(* ========================================================================= *)
(* HOL Light formalizations of some of the main theorems from the paper      *)
(* by Warren Ferguson, Jesse Bingham, Levent Erkok, John Harrison and        *)
(* Joe Leslie-Hurd: "Digit Serial Methods with Applications to               *)
(* Division and Square Root", IEEE Transactions on Computers, vol. 67,       *)
(* issue 3, pp. 449-456, 2017.                                               *)
(* ========================================================================= *)

(*** This dependency is just for some convex function basics.    ***)
(*** It is a bit extravagent for the small amount actually used. ***)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* The main proxy theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let THEOREM_V_1 = Miz3_inline.prove
 (`!(V:real) (beta:num->real) (omega:num->real) (DSF:num->real->real)
    (B:num->real) (H:num->real) (v:num->real) (Tl:num->real) (Tp:num->real)
    (PSI:num->real#real->real) (psi:num->real#real->real)
    (tau:num->real->real) (taup:num->real->real).

        // Environmental assumptions including nondecreasing property
        &0 <= V /\
        (!i. i >= 0 ==> beta i > &0) /\
        (!i. i >= 1 ==> (!x. abs (x - DSF i x) <= omega i)) /\
        (!i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs(Tl i))) /\
        (!i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\

        (!u. tau 0 u = u) /\
        (!i u. tau (i + 1) u =
               beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
        (!i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\

        // Computing recursively
        B 0 = &1 /\ H 0 = &0 /\ Tl 0 = V /\

        (!i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
        (!i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
        (!i. B (i + 1) = beta (i + 1) * B i) /\
        (!i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
        (!i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1))

        // Conclude loop invariant and bounds.
        ==> (!i. V = H i + Tl i / B i) /\
            (!i. i >= 0 ==> abs(Tl i) <= tau i V) /\
            (!i. i >= 0 ==> abs(Tp i) <= taup i V)`,

  ("@binding:Examples/digit_serial_methods.ml:18:4:THEOREM_V_1:0", {miz|!(V:real) (beta:num->real) (omega:num->real) (DSF:num->real->real) (B:num->real) 
    (H:num->real) (v:num->real) (Tl:num->real) (Tp:num->real) (PSI:num->real#real->real) 
    (psi:num->real#real->real) (tau:num->real->real) (taup:num->real->real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (V:real) /\
    (!(i:num).
         (i:num) >= 0
         ==> (real_gt:real->real->bool) ((beta:num->real) (i:num))
             ((real_of_num:num->real)0)) /\
    (!(i:num).
         (i:num) >= 1
         ==> (!(x:real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (x:real)
                  ((DSF:num->real->real) (i:num) (x:real))))
                  ((omega:num->real) (i:num)))) /\
    (!(i:num).
         (i:num) >= 0
         ==> (real_le:real->real->bool)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
             ((PSI:num->real#real->real) (i:num)
             ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))) /\
    (!(i:num) (x:real) (y:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) (x:real) (y:real)
         ==> (real_le:real->real->bool)
             ((PSI:num->real#real->real) (i:num) ((V:real),(x:real)))
             ((PSI:num->real#real->real) (i:num) ((V:real),(y:real)))) /\
    (!(u:real). (tau:num->real->real) 0 (u:real) = (u:real)) /\
    (!(i:num) (u:real).
         (tau:num->real->real) ((i:num) + 1) (u:real) =
         (real_add:real->real->real)
         ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
         ((real_mul:real->real->real)
          ((PSI:num->real#real->real) (i:num)
          ((u:real),(tau:num->real->real) (i:num) (u:real)))
         ((tau:num->real->real) (i:num) (u:real))))
         ((omega:num->real) ((i:num) + 1))) /\
    (!(i:num) (u:real).
         (taup:num->real->real) (i:num) (u:real) =
         (real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         ((PSI:num->real#real->real) (i:num)
         ((u:real),(tau:num->real->real) (i:num) (u:real))))
         ((tau:num->real->real) (i:num) (u:real))) /\
    (B:num->real) 0 = (real_of_num:num->real)1 /\
    (H:num->real) 0 = (real_of_num:num->real)0 /\
    (Tl:num->real) 0 = (V:real) /\
    (!(i:num).
         (Tp:num->real) (i:num) =
         (real_mul:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         ((psi:num->real#real->real) (i:num)
         ((V:real),(Tl:num->real) (i:num))))
         ((Tl:num->real) (i:num))) /\
    (!(i:num).
         (v:num->real) ((i:num) + 1) =
         (DSF:num->real->real) ((i:num) + 1)
         ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
         ((Tp:num->real) (i:num)))) /\
    (!(i:num).
         (B:num->real) ((i:num) + 1) =
         (real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
         ((B:num->real) (i:num))) /\
    (!(i:num).
         (H:num->real) ((i:num) + 1) =
         (real_add:real->real->real) ((H:num->real) (i:num))
         ((real_div:real->real->real) ((v:num->real) ((i:num) + 1))
         ((B:num->real) ((i:num) + 1)))) /\
    (!(i:num).
         (Tl:num->real) ((i:num) + 1) =
         (real_sub:real->real->real)
         ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
         ((Tl:num->real) (i:num)))
         ((v:num->real) ((i:num) + 1)))
    ==> (!(i:num).
             (V:real) =
             (real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num)))) /\
        (!(i:num).
             (i:num) >= 0
             ==> (real_le:real->real->bool)
                 ((real_abs:real->real) ((Tl:num->real) (i:num)))
                 ((tau:num->real->real) (i:num) (V:real))) /\
        (!(i:num).
             (i:num) >= 0
             ==> (real_le:real->real->bool)
                 ((real_abs:real->real) ((Tp:num->real) (i:num)))
                 ((taup:num->real->real) (i:num) (V:real))) [1]
proof
  !(omega:num->real) (beta:num->real) (v:num->real) (H:num->real) (B:num->real) 
      (Tl:num->real) (Tp:num->real) (PSI:num->real#real->real) (psi:num->real#real->real) 
      (DSF:num->real->real) (tau:num->real->real) (taup:num->real->real) 
      (V:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (V:real) /\
      (!(i:num).
           (i:num) >= 0
           ==> (real_gt:real->real->bool) ((beta:num->real) (i:num))
               ((real_of_num:num->real)0)) /\
      (!(i:num).
           (i:num) >= 1
           ==> (!(x:real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x:real)
                    ((DSF:num->real->real) (i:num) (x:real))))
                    ((omega:num->real) (i:num)))) /\
      (!(i:num).
           (i:num) >= 0
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((psi:num->real#real->real) (i:num)
               ((V:real),(Tl:num->real) (i:num))))
               ((PSI:num->real#real->real) (i:num)
               ((V:real),
                (real_abs:real->real) ((Tl:num->real) (i:num))))) /\
      (!(i:num) (x:real) (y:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) (x:real) (y:real)
           ==> (real_le:real->real->bool)
               ((PSI:num->real#real->real) (i:num) ((V:real),(x:real)))
               ((PSI:num->real#real->real) (i:num) ((V:real),(y:real)))) /\
      (!(u:real). (tau:num->real->real) 0 (u:real) = (u:real)) /\
      (!(i:num) (u:real).
           (tau:num->real->real) ((i:num) + 1) (u:real) =
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((beta:num->real) ((i:num) + 1))
           ((real_mul:real->real->real)
            ((PSI:num->real#real->real) (i:num)
            ((u:real),(tau:num->real->real) (i:num) (u:real)))
           ((tau:num->real->real) (i:num) (u:real))))
           ((omega:num->real) ((i:num) + 1))) /\
      (!(i:num) (u:real).
           (taup:num->real->real) (i:num) (u:real) =
           (real_mul:real->real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((PSI:num->real#real->real) (i:num)
           ((u:real),(tau:num->real->real) (i:num) (u:real))))
           ((tau:num->real->real) (i:num) (u:real))) /\
      (B:num->real) 0 = (real_of_num:num->real)1 /\
      (H:num->real) 0 = (real_of_num:num->real)0 /\
      (Tl:num->real) 0 = (V:real) /\
      (!(i:num).
           (Tp:num->real) (i:num) =
           (real_mul:real->real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((psi:num->real#real->real) (i:num)
           ((V:real),(Tl:num->real) (i:num))))
           ((Tl:num->real) (i:num))) /\
      (!(i:num).
           (v:num->real) ((i:num) + 1) =
           (DSF:num->real->real) ((i:num) + 1)
           ((real_mul:real->real->real)
            ((beta:num->real) ((i:num) + 1))
           ((Tp:num->real) (i:num)))) /\
      (!(i:num).
           (B:num->real) ((i:num) + 1) =
           (real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
           ((B:num->real) (i:num))) /\
      (!(i:num).
           (H:num->real) ((i:num) + 1) =
           (real_add:real->real->real) ((H:num->real) (i:num))
           ((real_div:real->real->real) ((v:num->real) ((i:num) + 1))
           ((B:num->real) ((i:num) + 1)))) /\
      (!(i:num).
           (Tl:num->real) ((i:num) + 1) =
           (real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((beta:num->real) ((i:num) + 1))
           ((Tl:num->real) (i:num)))
           ((v:num->real) ((i:num) + 1)))
      ==> (!(i:num).
               (V:real) =
               (real_add:real->real->real) ((H:num->real) (i:num))
               ((real_div:real->real->real) ((Tl:num->real) (i:num))
               ((B:num->real) (i:num)))) /\
          (!(i:num).
               (i:num) >= 0
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real) ((Tl:num->real) (i:num)))
                   ((tau:num->real->real) (i:num) (V:real))) /\
          (!(i:num).
               (i:num) >= 0
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real) ((Tp:num->real) (i:num)))
                   ((taup:num->real->real) (i:num) (V:real))) [2]
  proof
    let omega beta v H B Tl Tp be num->real;
    let PSI psi be num->real#real->real;
    let DSF tau taup be num->real->real;
    let V be real;
    (!(i:num).
    (Tl:num->real) ((i:num) + 1) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((Tl:num->real) (i:num)))
    ((v:num->real) ((i:num) + 1)))
    ==> (!(i:num).
    (H:num->real) ((i:num) + 1) =
    (real_add:real->real->real) ((H:num->real) (i:num))
    ((real_div:real->real->real) ((v:num->real) ((i:num) + 1))
    ((B:num->real) ((i:num) + 1))))
    ==> (!(i:num).
    (B:num->real) ((i:num) + 1) =
    (real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((B:num->real) (i:num)))
    ==> (!(i:num).
    (v:num->real) ((i:num) + 1) =
    (DSF:num->real->real) ((i:num) + 1)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((Tp:num->real) (i:num))))
    ==> (!(i:num).
    (Tp:num->real) (i:num) =
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((psi:num->real#real->real) (i:num)
    ((V:real),(Tl:num->real) (i:num))))
    ((Tl:num->real) (i:num)))
    ==> (Tl:num->real) 0 = (V:real)
    ==> (H:num->real) 0 = (real_of_num:num->real)0
    ==> (B:num->real) 0 = (real_of_num:num->real)1
    ==> (!(i:num) (u:real).
    (taup:num->real->real) (i:num) (u:real) =
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((PSI:num->real#real->real) (i:num)
    ((u:real),(tau:num->real->real) (i:num) (u:real))))
    ((tau:num->real->real) (i:num) (u:real)))
    ==> (!(i:num) (u:real).
    (tau:num->real->real) ((i:num) + 1) (u:real) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((real_mul:real->real->real)
    ((PSI:num->real#real->real) (i:num)
    ((u:real),(tau:num->real->real) (i:num) (u:real)))
    ((tau:num->real->real) (i:num) (u:real))))
    ((omega:num->real) ((i:num) + 1)))
    ==> (!(u:real). (tau:num->real->real) 0 (u:real) = (u:real))
    ==> (!(i:num) (x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool)
       ((PSI:num->real#real->real) (i:num) ((V:real),(x:real)))
       ((PSI:num->real#real->real) (i:num) ((V:real),(y:real))))
    ==> (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((psi:num->real#real->real) (i:num)
    ((V:real),(Tl:num->real) (i:num))))
    ((PSI:num->real#real->real) (i:num)
    ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num)))))
    ==> (!(i:num).
    1 <= (i:num)
    ==> (!(x:real).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (x:real)
            ((DSF:num->real->real) (i:num) (x:real))))
            ((omega:num->real) (i:num))))
    ==> (!(i:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((beta:num->real) (i:num)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (V:real)
    ==> (!(i:num).
    (V:real) =
    (real_add:real->real->real) ((H:num->real) (i:num))
    ((real_div:real->real->real) ((Tl:num->real) (i:num))
    ((B:num->real) (i:num)))) /\
    (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Tl:num->real) (i:num)))
    ((tau:num->real->real) (i:num) (V:real))) /\
    (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Tp:num->real) (i:num)))
    ((taup:num->real->real) (i:num) (V:real))) [3]
    proof
      assume !(i:num).
                 (Tl:num->real) ((i:num) + 1) =
                 (real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((beta:num->real) ((i:num) + 1))
                 ((Tl:num->real) (i:num)))
                 ((v:num->real) ((i:num) + 1)) [4];
      assume !(i:num).
                 (H:num->real) ((i:num) + 1) =
                 (real_add:real->real->real) ((H:num->real) (i:num))
                 ((real_div:real->real->real)
                  ((v:num->real) ((i:num) + 1))
                 ((B:num->real) ((i:num) + 1))) [5];
      assume !(i:num).
                 (B:num->real) ((i:num) + 1) =
                 (real_mul:real->real->real)
                 ((beta:num->real) ((i:num) + 1))
                 ((B:num->real) (i:num)) [6];
      assume !(i:num).
                 (v:num->real) ((i:num) + 1) =
                 (DSF:num->real->real) ((i:num) + 1)
                 ((real_mul:real->real->real)
                  ((beta:num->real) ((i:num) + 1))
                 ((Tp:num->real) (i:num))) [7];
      assume !(i:num).
                 (Tp:num->real) (i:num) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((psi:num->real#real->real) (i:num)
                 ((V:real),(Tl:num->real) (i:num))))
                 ((Tl:num->real) (i:num)) [8];
      assume (Tl:num->real) 0 = (V:real) [9];
      assume (H:num->real) 0 = (real_of_num:num->real)0 [10];
      assume (B:num->real) 0 = (real_of_num:num->real)1 [11];
      assume !(i:num) (u:real).
                 (taup:num->real->real) (i:num) (u:real) =
                 (real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((PSI:num->real#real->real) (i:num)
                 ((u:real),(tau:num->real->real) (i:num) (u:real))))
                 ((tau:num->real->real) (i:num) (u:real)) [12];
      assume !(i:num) (u:real).
                 (tau:num->real->real) ((i:num) + 1) (u:real) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((beta:num->real) ((i:num) + 1))
                 ((real_mul:real->real->real)
                  ((PSI:num->real#real->real) (i:num)
                  ((u:real),(tau:num->real->real) (i:num) (u:real)))
                 ((tau:num->real->real) (i:num) (u:real))))
                 ((omega:num->real) ((i:num) + 1)) [13];
      assume !(u:real). (tau:num->real->real) 0 (u:real) = (u:real) [14];
      assume !(i:num) (x:real) (y:real).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) /\
                 (real_le:real->real->bool) (x:real) (y:real)
                 ==> (real_le:real->real->bool)
                     ((PSI:num->real#real->real) (i:num)
                     ((V:real),(x:real)))
                     ((PSI:num->real#real->real) (i:num)
                     ((V:real),(y:real))) [15];
      assume !(i:num).
                 (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((psi:num->real#real->real) (i:num)
                 ((V:real),(Tl:num->real) (i:num))))
                 ((PSI:num->real#real->real) (i:num)
                 ((V:real),
                  (real_abs:real->real) ((Tl:num->real) (i:num)))) [16];
      assume !(i:num).
                 1 <= (i:num)
                 ==> (!(x:real).
                          (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          ((DSF:num->real->real) (i:num) (x:real))))
                          ((omega:num->real) (i:num))) [17];
      assume !(i:num).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((beta:num->real) (i:num)) [18];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (V:real) [19];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((B:num->real) 0) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_01; ADD1; REAL_LT_MUL]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4;
      !(i:num).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((B:num->real) (i:num))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((B:num->real) ((SUC:num->num) (i:num))) [21]
      proof
        let i be num;
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((B:num->real) (i:num)) [22];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_01; ADD1; REAL_LT_MUL]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,22;
      !(i:num).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((B:num->real) (i:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,20,21;
      (!(i:num).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((B:num->real) (i:num)))
      ==> (!(i:num).
               (V:real) =
               (real_add:real->real->real) ((H:num->real) (i:num))
               ((real_div:real->real->real) ((Tl:num->real) (i:num))
               ((B:num->real) (i:num)))) /\
          (!(i:num).
               (real_le:real->real->bool)
               ((real_abs:real->real) ((Tl:num->real) (i:num)))
               ((tau:num->real->real) (i:num) (V:real))) /\
          (!(i:num).
               (real_le:real->real->bool)
               ((real_abs:real->real) ((Tp:num->real) (i:num)))
               ((taup:num->real->real) (i:num) (V:real))) [24]
      proof
        assume !(i:num).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((B:num->real) (i:num)) [25];
        (!(i:num).
             (real_le:real->real->bool)
             ((real_abs:real->real) ((Tl:num->real) (i:num)))
             ((tau:num->real->real) (i:num) (V:real)))
        ==> (!(i:num).
                 (real_add:real->real->real) ((H:num->real) (i:num))
                 ((real_div:real->real->real) ((Tl:num->real) (i:num))
                 ((B:num->real) (i:num))) =
                 (V:real))
        ==> (!(i:num).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) ((Tp:num->real) (i:num)))
                 ((taup:num->real->real) (i:num) (V:real))) [26]
        proof
          assume !(i:num).
                     (real_le:real->real->bool)
                     ((real_abs:real->real) ((Tl:num->real) (i:num)))
                     ((tau:num->real->real) (i:num) (V:real)) [27];
          assume !(i:num).
                     (real_add:real->real->real)
                     ((H:num->real) (i:num))
                     ((real_div:real->real->real)
                      ((Tl:num->real) (i:num))
                     ((B:num->real) (i:num))) =
                     (V:real) [28];
          !(i:num).
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               ((psi:num->real#real->real) (i:num)
               ((V:real),(Tl:num->real) (i:num)))))
              ((real_abs:real->real) ((Tl:num->real) (i:num))))
              ((real_mul:real->real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               ((PSI:num->real#real->real) (i:num)
               ((V:real),(tau:num->real->real) (i:num) (V:real))))
              ((tau:num->real->real) (i:num) (V:real))) [29]
          proof
            let i be num;
            (real_le:real->real->bool)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ABS_POS]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num)))) /\
            (real_le:real->real->bool)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,30;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term "(PSI:num->real#real->real) i (V,abs(Tl i))")),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,31;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real)))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "abs(x) <= a ==> abs(&1 + x) <= &1 + a"))),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,32;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real)))) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) ((Tl:num->real) (i:num))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) (i:num)))
            ((tau:num->real->real) (i:num) (V:real)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_POS]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_MUL]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,28,27,29;
        (!(i:num).
             (V:real) =
             (real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num)))) /\
        (!(i:num).
             (real_le:real->real->bool)
             ((real_abs:real->real) ((Tl:num->real) (i:num)))
             ((tau:num->real->real) (i:num) (V:real)))
        ==> (!(i:num).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) ((Tp:num->real) (i:num)))
                 ((taup:num->real->real) (i:num) (V:real))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,26;
        (V:real) =
        (real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_div:real->real->real) (V:real)
        ((real_of_num:num->real)1)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (V:real))
        (V:real) [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25;
        (V:real) =
        (real_add:real->real->real) ((H:num->real) 0)
        ((real_div:real->real->real) ((Tl:num->real) 0)
        ((B:num->real) 0)) /\
        (real_le:real->real->bool)
        ((real_abs:real->real) ((Tl:num->real) 0))
        ((tau:num->real->real) 0 (V:real)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,36;
        !(i:num).
            (V:real) =
            (real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) (i:num)))
            ((tau:num->real->real) (i:num) (V:real))
            ==> (V:real) =
                (real_add:real->real->real)
                ((H:num->real) ((SUC:num->num) (i:num)))
                ((real_div:real->real->real)
                 ((Tl:num->real) ((SUC:num->num) (i:num)))
                ((B:num->real) ((SUC:num->num) (i:num)))) /\
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((Tl:num->real) ((SUC:num->num) (i:num))))
                ((tau:num->real->real) ((SUC:num->num) (i:num))
                (V:real)) [38]
        proof
          let i be num;
          assume (V:real) =
                 (real_add:real->real->real) ((H:num->real) (i:num))
                 ((real_div:real->real->real) ((Tl:num->real) (i:num))
                 ((B:num->real) (i:num))) /\
                 (real_le:real->real->bool)
                 ((real_abs:real->real) ((Tl:num->real) (i:num)))
                 ((tau:num->real->real) (i:num) (V:real)) [39];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((beta:num->real) ((i:num) + 1)) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((B:num->real) (i:num)) [40]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((beta:num->real) ((i:num) + 1)) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((B:num->real) (i:num))
          ==> (real_add:real->real->real) ((H:num->real) (i:num))
              ((real_div:real->real->real) ((Tl:num->real) (i:num))
              ((B:num->real) (i:num))) =
              (real_add:real->real->real)
              ((real_add:real->real->real) ((H:num->real) (i:num))
              ((real_div:real->real->real)
               ((DSF:num->real->real) ((i:num) + 1)
               ((real_mul:real->real->real)
                ((beta:num->real) ((i:num) + 1))
               ((real_mul:real->real->real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((psi:num->real#real->real) (i:num)
                ((real_add:real->real->real) ((H:num->real) (i:num))
                 ((real_div:real->real->real) ((Tl:num->real) (i:num))
                 ((B:num->real) (i:num))),
                 (Tl:num->real) (i:num))))
               ((Tl:num->real) (i:num)))))
              ((real_mul:real->real->real)
               ((beta:num->real) ((i:num) + 1))
              ((B:num->real) (i:num)))))
              ((real_div:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((beta:num->real) ((i:num) + 1))
                ((Tl:num->real) (i:num)))
               ((DSF:num->real->real) ((i:num) + 1)
               ((real_mul:real->real->real)
                ((beta:num->real) ((i:num) + 1))
               ((real_mul:real->real->real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((psi:num->real#real->real) (i:num)
                ((real_add:real->real->real) ((H:num->real) (i:num))
                 ((real_div:real->real->real) ((Tl:num->real) (i:num))
                 ((B:num->real) (i:num))),
                 (Tl:num->real) (i:num))))
               ((Tl:num->real) (i:num))))))
              ((real_mul:real->real->real)
               ((beta:num->real) ((i:num) + 1))
              ((B:num->real) (i:num)))) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39;
          (real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real) ((Tl:num->real) (i:num))
          ((B:num->real) (i:num))) =
          (real_add:real->real->real)
          ((real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real)
           ((DSF:num->real->real) ((i:num) + 1)
           ((real_mul:real->real->real)
            ((beta:num->real) ((i:num) + 1))
           ((real_mul:real->real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((psi:num->real#real->real) (i:num)
            ((real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num))),
             (Tl:num->real) (i:num))))
           ((Tl:num->real) (i:num)))))
          ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
          ((B:num->real) (i:num)))))
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tl:num->real) (i:num)))
           ((DSF:num->real->real) ((i:num) + 1)
           ((real_mul:real->real->real)
            ((beta:num->real) ((i:num) + 1))
           ((real_mul:real->real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((psi:num->real#real->real) (i:num)
            ((real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num))),
             (Tl:num->real) (i:num))))
           ((Tl:num->real) (i:num))))))
          ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
          ((B:num->real) (i:num)))) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < beta (i + 1) /\\ &0 < B i") MP_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39,40,41;
          (real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real) ((Tl:num->real) (i:num))
          ((B:num->real) (i:num))) =
          (real_add:real->real->real)
          ((H:num->real) ((SUC:num->num) (i:num)))
          ((real_div:real->real->real)
           ((Tl:num->real) ((SUC:num->num) (i:num)))
          ((B:num->real) ((SUC:num->num) (i:num)))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD1]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39,42;
          (real_le:real->real->bool)
          ((real_abs:real->real) ((Tl:num->real) (i:num)))
          ((tau:num->real->real) (i:num) (V:real))
          ==> (real_add:real->real->real) ((H:num->real) (i:num))
              ((real_div:real->real->real) ((Tl:num->real) (i:num))
              ((B:num->real) (i:num))) =
              (V:real)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((Tl:num->real) ((SUC:num->num) (i:num))))
              ((tau:num->real->real) ((SUC:num->num) (i:num))
              ((real_add:real->real->real) ((H:num->real) (i:num))
              ((real_div:real->real->real) ((Tl:num->real) (i:num))
              ((B:num->real) (i:num))))) [44]
          proof
            assume (real_le:real->real->bool)
                   ((real_abs:real->real) ((Tl:num->real) (i:num)))
                   ((tau:num->real->real) (i:num) (V:real)) [45];
            assume (real_add:real->real->real) ((H:num->real) (i:num))
                   ((real_div:real->real->real)
                    ((Tl:num->real) (i:num))
                   ((B:num->real) (i:num))) =
                   (V:real) [46];
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tl:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((Tl:num->real) (i:num)))))))
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((Tl:num->real) (i:num))))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((Tl:num->real) (i:num)))))))) [47]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45;
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) ((i:num) + 1)))
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num))))))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,47;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real) ((beta:num->real) ((i:num) + 1)))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num))))) [49]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_ARITH (parse_term "&0 < x ==> abs x = x"); REAL_LE_REFL]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_mul:real->real->real)
             ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
            ((real_mul:real->real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num)))
            ((Tl:num->real) (i:num)))))
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num))))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NEG]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,49;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_mul:real->real->real)
             ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
            ((real_mul:real->real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num)))
            ((Tl:num->real) (i:num)))))
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num))))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num))))))
            ((omega:num->real) ((i:num) + 1)) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "1 <= i + 1")]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,50;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num)))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((omega:num->real) ((i:num) + 1))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "abs(x) <= a /\\ abs(y) <= b ==> abs(x + y) <= a + b"))),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,51;
            (real_le:real->real->bool)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [53]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ABS_POS]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num)))) /\
            (real_le:real->real->bool)
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,53;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term "(PSI:num->real#real->real) i (V,abs(Tl i))")),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,54;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num)))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((psi:num->real#real->real) (i:num)
            ((V:real),(Tl:num->real) (i:num))))
            ((PSI:num->real#real->real) (i:num)
            ((V:real),(tau:num->real->real) (i:num) (V:real))) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) ((Tl:num->real) (i:num))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) (i:num)))
            ((tau:num->real->real) (i:num) (V:real)) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_POS]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,55;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num))))
            ((real_mul:real->real->real)
             ((PSI:num->real#real->real) (i:num)
             ((V:real),(tau:num->real->real) (i:num) (V:real)))
            ((tau:num->real->real) (i:num) (V:real))) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,56;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((psi:num->real#real->real) (i:num)
             ((V:real),(Tl:num->real) (i:num))))
            ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((real_mul:real->real->real)
             ((PSI:num->real#real->real) (i:num)
             ((V:real),(tau:num->real->real) (i:num) (V:real)))
            ((tau:num->real->real) (i:num) (V:real)))) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LMUL_EQ]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,57;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((omega:num->real) ((i:num) + 1)))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((PSI:num->real#real->real) (i:num)
              ((V:real),(tau:num->real->real) (i:num) (V:real)))
             ((tau:num->real->real) (i:num) (V:real))))
            ((omega:num->real) ((i:num) + 1))) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_RADD]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,58;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((omega:num->real) ((i:num) + 1)))
            ((tau:num->real->real) ((i:num) + 1)
            ((real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))))) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,59;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num)))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((omega:num->real) ((i:num) + 1))) /\
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num))))
             ((real_abs:real->real) ((Tl:num->real) (i:num)))))
            ((omega:num->real) ((i:num) + 1)))
            ((tau:num->real->real) ((i:num) + 1)
            ((real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))))) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,52,60;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num)))))))
            ((tau:num->real->real) ((i:num) + 1)
            ((real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))))) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term
     "beta (i + 1) * abs(psi i (V:real,Tl i)) * abs(Tl i) + omega(i + 1)")),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,61;
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) ((i:num) + 1)))
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num))))))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((beta:num->real) ((i:num) + 1)))
             ((real_mul:real->real->real)
              ((psi:num->real#real->real) (i:num)
              ((V:real),(Tl:num->real) (i:num)))
             ((Tl:num->real) (i:num))))
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((beta:num->real) ((i:num) + 1))
             ((Tp:num->real) (i:num)))
            ((DSF:num->real->real) ((i:num) + 1)
            ((real_mul:real->real->real)
             ((beta:num->real) ((i:num) + 1))
            ((Tp:num->real) (i:num)))))))
            ((tau:num->real->real) ((i:num) + 1)
            ((real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))))) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,48,62;
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) ((i:num) + 1)))
            ((tau:num->real->real) ((i:num) + 1)
            ((real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))))) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term
     "abs(-- beta (i + 1)  * psi i (V:real,Tl i) * Tl i +\n        (beta (i + 1) * Tp i - DSF (i + 1) (beta (i + 1) * Tp i)))")),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,46,45,64;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((Tl:num->real) ((SUC:num->num) (i:num))))
          ((tau:num->real->real) ((SUC:num->num) (i:num))
          ((real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real) ((Tl:num->real) (i:num))
          ((B:num->real) (i:num))))) [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ((o) ASSUME_TAC GSYM))),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39,44;
          (real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real) ((Tl:num->real) (i:num))
          ((B:num->real) (i:num))) =
          (real_add:real->real->real)
          ((H:num->real) ((SUC:num->num) (i:num)))
          ((real_div:real->real->real)
           ((Tl:num->real) ((SUC:num->num) (i:num)))
          ((B:num->real) ((SUC:num->num) (i:num)))) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((Tl:num->real) ((SUC:num->num) (i:num))))
          ((tau:num->real->real) ((SUC:num->num) (i:num))
          ((real_add:real->real->real) ((H:num->real) (i:num))
          ((real_div:real->real->real) ((Tl:num->real) (i:num))
          ((B:num->real) (i:num))))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39,43,65;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,39,66;
        !(i:num).
            (V:real) =
            (real_add:real->real->real) ((H:num->real) (i:num))
            ((real_div:real->real->real) ((Tl:num->real) (i:num))
            ((B:num->real) (i:num))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real) ((Tl:num->real) (i:num)))
            ((tau:num->real->real) (i:num) (V:real)) [67]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,37,38;
        (!(i:num).
             (V:real) =
             (real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num)))) /\
        (!(i:num).
             (real_le:real->real->bool)
             ((real_abs:real->real) ((Tl:num->real) (i:num)))
             ((tau:num->real->real) (i:num) (V:real))) [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,67;
        ((!(i:num).
              (V:real) =
              (real_add:real->real->real) ((H:num->real) (i:num))
              ((real_div:real->real->real) ((Tl:num->real) (i:num))
              ((B:num->real) (i:num)))) /\
         (!(i:num).
              (real_le:real->real->bool)
              ((real_abs:real->real) ((Tl:num->real) (i:num)))
              ((tau:num->real->real) (i:num) (V:real)))
         ==> (!(i:num).
                  (real_le:real->real->bool)
                  ((real_abs:real->real) ((Tp:num->real) (i:num)))
                  ((taup:num->real->real) (i:num) (V:real)))) /\
        (!(i:num).
             (V:real) =
             (real_add:real->real->real) ((H:num->real) (i:num))
             ((real_div:real->real->real) ((Tl:num->real) (i:num))
             ((B:num->real) (i:num)))) /\
        (!(i:num).
             (real_le:real->real->bool)
             ((real_abs:real->real) ((Tl:num->real) (i:num)))
             ((tau:num->real->real) (i:num) (V:real))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,35,68;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(p /\\ q ==> r) /\\ p /\\ q ==> p /\\ q /\\ r"))),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25,69;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i:num. &0 < B i") ASSUME_TAC),19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,23,24;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (V:real) /\
    (!(i:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((beta:num->real) (i:num))) /\
    (!(i:num).
    1 <= (i:num)
    ==> (!(x:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real)
        ((DSF:num->real->real) (i:num) (x:real))))
        ((omega:num->real) (i:num)))) /\
    (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((psi:num->real#real->real) (i:num) ((V:real),(Tl:num->real) (i:num))))
    ((PSI:num->real#real->real) (i:num)
    ((V:real),(real_abs:real->real) ((Tl:num->real) (i:num))))) /\
    (!(i:num) (x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool)
    ((PSI:num->real#real->real) (i:num) ((V:real),(x:real)))
    ((PSI:num->real#real->real) (i:num) ((V:real),(y:real)))) /\
    (!(u:real). (tau:num->real->real) 0 (u:real) = (u:real)) /\
    (!(i:num) (u:real).
    (tau:num->real->real) ((i:num) + 1) (u:real) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((real_mul:real->real->real)
    ((PSI:num->real#real->real) (i:num)
    ((u:real),(tau:num->real->real) (i:num) (u:real)))
    ((tau:num->real->real) (i:num) (u:real))))
    ((omega:num->real) ((i:num) + 1))) /\
    (!(i:num) (u:real).
    (taup:num->real->real) (i:num) (u:real) =
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((PSI:num->real#real->real) (i:num)
    ((u:real),(tau:num->real->real) (i:num) (u:real))))
    ((tau:num->real->real) (i:num) (u:real))) /\
    (B:num->real) 0 = (real_of_num:num->real)1 /\
    (H:num->real) 0 = (real_of_num:num->real)0 /\
    (Tl:num->real) 0 = (V:real) /\
    (!(i:num).
    (Tp:num->real) (i:num) =
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((psi:num->real#real->real) (i:num) ((V:real),(Tl:num->real) (i:num))))
    ((Tl:num->real) (i:num))) /\
    (!(i:num).
    (v:num->real) ((i:num) + 1) =
    (DSF:num->real->real) ((i:num) + 1)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((Tp:num->real) (i:num)))) /\
    (!(i:num).
    (B:num->real) ((i:num) + 1) =
    (real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((B:num->real) (i:num))) /\
    (!(i:num).
    (H:num->real) ((i:num) + 1) =
    (real_add:real->real->real) ((H:num->real) (i:num))
    ((real_div:real->real->real) ((v:num->real) ((i:num) + 1))
    ((B:num->real) ((i:num) + 1)))) /\
    (!(i:num).
    (Tl:num->real) ((i:num) + 1) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) ((beta:num->real) ((i:num) + 1))
    ((Tl:num->real) (i:num)))
    ((v:num->real) ((i:num) + 1)))
    ==> (!(i:num).
    (V:real) =
    (real_add:real->real->real) ((H:num->real) (i:num))
    ((real_div:real->real->real) ((Tl:num->real) (i:num))
    ((B:num->real) (i:num)))) /\
    (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Tl:num->real) (i:num)))
    ((tau:num->real->real) (i:num) (V:real))) /\
    (!(i:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Tp:num->real) (i:num)))
    ((taup:num->real->real) (i:num) (V:real))) [70]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GE; real_gt; real_gt; LE_0]),70;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Restricted posynomials (definition V.2)                                   *)
(* ------------------------------------------------------------------------- *)

let posynomial = new_definition
 `posynomial p <=>
  ?c (n:num->real) k.
        (!i. 1 <= i /\ i <= k ==> c i > &0 /\ integer(n i)) /\
        (!v. &0 < v ==> sum (1..k) (\i. c i * v rpow (n i)) = p v)`;;

let POSYNOMIAL_0 = Miz3_inline.prove
 (`posynomial (\v. &0)`,
  ("@binding:Examples/digit_serial_methods.ml:119:4:POSYNOMIAL_0:0", {miz|posynomial (\v. &0)
proof
  (forall i.
       1 <= i /\ i <= 0 ==> (\i. &1) i > &0 /\ integer ((\i. &0) i)) /\
  (forall v.
       &0 < v ==> sum (1..0) (\i. (\i. &1) i * v rpow (\i. &0) i) = &0) [sufficient2] by (REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  exists c n k.
      (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
      (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = &0) [sufficient] by MAP_EVERY EXISTS_TAC
    [`(\i. &1):num->real`;
    `(\i. &0):num->real`;
    `0`], sufficient2;
qed by REWRITE_TAC [posynomial], sufficient;
|miz}));;

let POSYNOMIAL_1 = Miz3_inline.prove
 (`posynomial (\v. &1)`,
  ("@binding:Examples/digit_serial_methods.ml:125:4:POSYNOMIAL_1:0", {miz|posynomial (\v. &1)
proof
  (forall i.
       1 <= i /\ i <= 1 ==> (\i. &1) i > &0 /\ integer ((\i. &0) i)) /\
  (forall v.
       &0 < v ==> sum (1..1) (\i. (\i. &1) i * v rpow (\i. &0) i) = &1) [sufficient2] by (REWRITE_TAC [INTEGER_CLOSED; SUM_SING_NUMSEG; RPOW_POW] THEN REAL_ARITH_TAC);
  exists c n k.
      (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
      (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = &1) [sufficient] by MAP_EVERY EXISTS_TAC
    [`(\i. &1):num->real`;
    `(\i. &0):num->real`;
    `1`], sufficient2;
qed by REWRITE_TAC [posynomial], sufficient;
|miz}));;

let POSYNOMIAL_CMUL = Miz3_inline.prove
 (`!p c. posynomial p /\ &0 < c ==> posynomial(\v. c * p(v))`,
  ("@binding:Examples/digit_serial_methods.ml:131:4:POSYNOMIAL_CMUL:0", {miz|forall p c. posynomial p /\ &0 < c ==> posynomial (\v. c * p v)
proof
  let p be real->real;
  let c be real;
  now [sufficient]
    assume &0 < c [hyp];
    thus posynomial p ==> posynomial (\v. c * p v)
    proof
      now [sufficient3]
        let d be num->real;
        thus (exists n k.
             (forall i. 1 <= i /\ i <= k ==> d i > &0 /\ integer (n i)) /\
             (forall v. &0 < v ==> sum (1..k) (\i. d i * v rpow n i) = p v))
        ==> (exists n k.
                 (forall i.
                      1 <= i /\ i <= k
                      ==> (\i. c * d i) i > &0 /\ integer (n i)) /\
                 (forall v.
                      &0 < v
                      ==> sum (1..k) (\i. (\i. c * d i) i * v rpow n i) =
                          c * p v))
        proof
          now [sufficient4]
            let k be num;
            let n be num->real;
            thus (forall i. 1 <= i /\ i <= k ==> d i > &0 /\ integer (n i)) /\
            (forall v. &0 < v ==> sum (1..k) (\i. d i * v rpow n i) = p v)
            ==> (forall i.
                     1 <= i /\ i <= k ==> (\i. c * d i) i > &0 /\ integer (n i)) /\
                (forall v.
                     &0 < v
                     ==> sum (1..k) (\i. (\i. c * d i) i * v rpow n i) = c * p v) by (SIMP_TAC [SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [real_gt; REAL_LT_MUL]), hyp;
          end;
        qed by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, sufficient4;
      end;
      (exists c n k.
           (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
           (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v))
      ==> (exists c' n k.
               (forall i. 1 <= i /\ i <= k ==> c' i > &0 /\ integer (n i)) /\
               (forall v.
                    &0 < v ==> sum (1..k) (\i. c' i * v rpow n i) = c * p v)) [sufficient2] by DISCH_THEN
        (X_CHOOSE_THEN `d:num->real`
           (fun th ->
              then_ (EXISTS_TAC `(\i. c * d i):num->real`)
                (MP_TAC th))), hyp, sufficient3;
    qed by REWRITE_TAC [posynomial], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient;
|miz}));;

let POSYNOMIAL_CONST = Miz3_inline.prove
 (`!c. &0 <= c ==> posynomial (\v. c)`,
  ("@binding:Examples/digit_serial_methods.ml:141:4:POSYNOMIAL_CONST:0", {miz|forall c. &0 <= c ==> posynomial (\v. c)
proof
  now [first]
    let c be real;
    assume c = &0 [hyp];
    thus posynomial (\v. c) by ASM_REWRITE_TAC [POSYNOMIAL_0], hyp;
  end;
  now [second]
    let c be real;
    assume &0 < c [hyp2];
    thus posynomial (\v. c)
    proof
      posynomial (\v. &1) /\ &0 < c [sufficient3] by ASM_REWRITE_TAC [POSYNOMIAL_1], hyp2;
      posynomial (\v. c * &1) [sufficient2] by MATCH_MP_TAC POSYNOMIAL_CMUL, sufficient3;
    qed by GEN_REWRITE_TAC ((o) RAND_CONV ABS_CONV) [GSYM REAL_MUL_RID], hyp2, sufficient2;
  end;
  forall c. c = &0 \/ &0 < c ==> posynomial (\v. c) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [REAL_ARITH `&0 <= c <=> c = &0 \/ &0 < c`], sufficient;
|miz}));;

let POSYNOMIAL_VPOWMUL = Miz3_inline.prove
 (`!p n. posynomial p /\ integer n ==> posynomial(\v. p(v) * v rpow n)`,
  ("@binding:Examples/digit_serial_methods.ml:149:4:POSYNOMIAL_VPOWMUL:0", {miz|forall p n.
    posynomial p /\ integer n ==> posynomial (\v. p v * v rpow n)
proof
  let p be real->real;
  let n be real;
  now [sufficient]
    assume integer n [hyp];
    thus posynomial p ==> posynomial (\v. p v * v rpow n)
    proof
      forall c.
          (exists n k.
               (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
               (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v))
          ==> (exists n' k.
                   (forall i.
                        1 <= i /\ i <= k ==> c i > &0 /\ integer (n' i)) /\
                   (forall v.
                        &0 < v
                        ==> sum (1..k) (\i. c i * v rpow n' i) =
                            p v * v rpow n)) [sufficient3]
      proof
        let c be num->real;
        forall k.
            (exists n.
                 (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
                 (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v))
            ==> (exists n'.
                     (forall i.
                          1 <= i /\ i <= k ==> c i > &0 /\ integer (n' i)) /\
                     (forall v.
                          &0 < v
                          ==> sum (1..k) (\i. c i * v rpow n' i) =
                              p v * v rpow n)) [sufficient5]
        proof
          let k be num;
          now [sufficient6]
            let nn be num->real;
            assume forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (nn i) [hyp2];
            assume forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow nn i) = p v [hyp3];
            thus exists n'.
                (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n' i)) /\
                (forall v.
                     &0 < v ==> sum (1..k) (\i. c i * v rpow n' i) = p v * v rpow n)
            proof
              take \i. nn i + n;
            qed by ASM_SIMP_TAC [RPOW_ADD; REAL_MUL_ASSOC; SUM_RMUL; INTEGER_CLOSED], hyp, hyp2, hyp3;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `nn:num->real` STRIP_ASSUME_TAC), hyp, sufficient6;
        (exists k n.
             (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
             (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v))
        ==> (exists k n'.
                 (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n' i)) /\
                 (forall v.
                      &0 < v
                      ==> sum (1..k) (\i. c i * v rpow n' i) = p v * v rpow n)) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
      qed by GEN_REWRITE_TAC BINOP_CONV [SWAP_EXISTS_THM], hyp, sufficient4;
      (exists c n k.
           (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
           (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v))
      ==> (exists c n' k.
               (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n' i)) /\
               (forall v.
                    &0 < v
                    ==> sum (1..k) (\i. c i * v rpow n' i) = p v * v rpow n)) [sufficient2] by MATCH_MP_TAC MONO_EXISTS, sufficient3;
    qed by REWRITE_TAC [posynomial], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient;
|miz}));;

let POSYNOMIAL_VMUL = Miz3_inline.prove
 (`!p. posynomial p ==> posynomial(\v. p(v) * v)`,
  ("@binding:Examples/digit_serial_methods.ml:160:4:POSYNOMIAL_VMUL:0", {miz|forall p. posynomial p ==> posynomial (\v. p v * v)
proof
  let p be real->real;
  assume posynomial p [hyp];
  (posynomial p /\ integer (&1) ==> posynomial (\v. p v * v rpow &1))
  ==> posynomial (\v. p v * v) [sufficient] by ASM_REWRITE_TAC [RPOW_POW; REAL_POW_1; INTEGER_CLOSED], hyp;
qed by MP_TAC
  (ISPECL [`p:real->real`; `&1:real`]
     POSYNOMIAL_VPOWMUL), hyp, sufficient;
|miz}));;

let POSYNOMIAL_VDIV = Miz3_inline.prove
 (`!p. posynomial p ==> posynomial(\v. p(v) / v)`,
  ("@binding:Examples/digit_serial_methods.ml:166:4:POSYNOMIAL_VDIV:0", {miz|forall p. posynomial p ==> posynomial (\v. p v / v)
proof
  let p be real->real;
  assume posynomial p [hyp];
  (posynomial p /\ integer (-- &1)
   ==> posynomial (\v. p v * v rpow -- &1))
  ==> posynomial (\v. p v / v) [sufficient] by ASM_SIMP_TAC [RPOW_POW; real_div; RPOW_NEG; REAL_POW_1; INTEGER_CLOSED], hyp;
qed by MP_TAC
  (ISPECL [`p:real->real`; `-- &1:real`]
     POSYNOMIAL_VPOWMUL), hyp, sufficient;
|miz}));;

let POSYNOMIAL_V = Miz3_inline.prove
 (`posynomial(\v. v)`,
  ("@binding:Examples/digit_serial_methods.ml:172:4:POSYNOMIAL_V:0", {miz|posynomial (\v. v)
proof
  posynomial (\v. &1) [sufficient2] by REWRITE_TAC [POSYNOMIAL_1];
  posynomial (\v. &1 * v) [sufficient] by MATCH_MP_TAC POSYNOMIAL_VMUL, sufficient2;
qed by GEN_REWRITE_TAC ((o) RAND_CONV ABS_CONV) [GSYM REAL_MUL_LID], sufficient;
|miz}));;

let POSYNOMIAL_ADD = Miz3_inline.prove
 (`!p q. posynomial p /\ posynomial q ==> posynomial(\v. p v + q v)`,
  ("@binding:Examples/digit_serial_methods.ml:177:4:POSYNOMIAL_ADD:0", {miz|forall p q. posynomial p /\ posynomial q ==> posynomial (\v. p v + q v)
proof
  let p q be real->real;
  now [sufficient2]
    let m be num;
    let c1 n1 be num->real;
    thus (forall i. 1 <= i ==> i <= m ==> c1 i > &0 /\ integer (n1 i))
    ==> (forall v. &0 < v ==> sum (1..m) (\i. c1 i * v rpow n1 i) = p v)
    ==> (forall c n k.
             (forall i. 1 <= i ==> i <= k ==> c i > &0 /\ integer (n i))
             ==> (forall v.
                      &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = q v)
             ==> (exists c n k.
                      (forall i.
                           1 <= i ==> i <= k ==> c i > &0 /\ integer (n i)) /\
                      (forall v.
                           &0 < v
                           ==> sum (1..k) (\i. c i * v rpow n i) =
                               p v + q v)))
    proof
      assume forall i. 1 <= i ==> i <= m ==> c1 i > &0 /\ integer (n1 i) [hyp];
      assume forall v. &0 < v ==> sum (1..m) (\i. c1 i * v rpow n1 i) = p v [hyp2];
      now [sufficient3]
        let n be num;
        let c2 n2 be num->real;
        thus (forall i. 1 <= i ==> i <= n ==> c2 i > &0 /\ integer (n2 i))
        ==> (forall v. &0 < v ==> sum (1..n) (\i. c2 i * v rpow n2 i) = q v)
        ==> (exists c n k.
                 (forall i. 1 <= i ==> i <= k ==> c i > &0 /\ integer (n i)) /\
                 (forall v.
                      &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v + q v))
        proof
          assume forall i. 1 <= i ==> i <= n ==> c2 i > &0 /\ integer (n2 i) [hyp3];
          assume forall v. &0 < v ==> sum (1..n) (\i. c2 i * v rpow n2 i) = q v [hyp4];
          take \i. if i <= m then c1 i else c2 (i - m);
          take \i. if i <= m then n1 i else n2 (i - m);
          take m + n;
          (forall i.
               1 <= i
               ==> i <= m + n
               ==> (if i <= m then c1 i else c2 (i - m)) > &0 /\
                   integer (if i <= m then n1 i else n2 (i - m))) /\
          (forall v.
               &0 < v
               ==> sum (1..m + n)
                   (\i.
                        (if i <= m then c1 i else c2 (i - m)) *
                        v rpow (if i <= m then n1 i else n2 (i - m))) =
                   p v + q v) [sufficient4]
          proof
            thus forall i.
                1 <= i
                ==> i <= m + n
                ==> (if i <= m then c1 i else c2 (i - m)) > &0 /\
                    integer (if i <= m then n1 i else n2 (i - m))
            proof
              now [first]
                let i be num;
                assume 1 <= i [hyp6];
                assume i <= m + n [hyp7];
                thus (if i <= m then c1 i else c2 (i - m)) > &0
                proof
                  cases;
                  suppose i <= m [case_hyp];
                  qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp6, hyp7, case_hyp;
                  suppose ~(i <= m) [case_hyp2];
                    c2 (i - m) > &0 [reduced] by ASM_MESON_TAC
                      [ARITH_RULE
                         `~(i:num <= m) /\ i <= m + n ==> 1 <= i - m /\ i - m <= n`], hyp, hyp2, hyp3, hyp4, hyp6, hyp7, case_hyp2;
                  qed by REWRITE_TAC, case_hyp2, reduced;
                end;
              end;
              now [second]
                let i be num;
                assume 1 <= i [hyp8];
                assume i <= m + n [hyp9];
                thus integer (if i <= m then n1 i else n2 (i - m))
                proof
                  cases;
                  suppose i <= m [case_hyp3];
                  qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp8, hyp9, case_hyp3;
                  suppose ~(i <= m) [case_hyp4];
                    integer (n2 (i - m)) [reduced2] by ASM_MESON_TAC
                      [ARITH_RULE
                         `~(i:num <= m) /\ i <= m + n ==> 1 <= i - m /\ i - m <= n`], hyp, hyp2, hyp3, hyp4, hyp8, hyp9, case_hyp4;
                  qed by REWRITE_TAC, case_hyp4, reduced2;
                end;
              end;
            qed by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, first, second;
            thus forall v.
                &0 < v
                ==> sum (1..m + n)
                    (\i.
                         (if i <= m then c1 i else c2 (i - m)) *
                         v rpow (if i <= m then n1 i else n2 (i - m))) =
                    p v + q v
            proof
              let v be real;
              assume &0 < v [hyp5];
              sum {i | 1 <= i /\ i <= m} (\i. c1 i * v rpow n1 i) +
              sum {i | 1 + m <= i /\ i <= n + m} (\i. c2 (i - m) * v rpow n2 (i - m)) =
              p v + q v [sufficient7] by (REWRITE_TAC [GSYM numseg; SUM_OFFSET; ADD_SUB] THEN ASM_SIMP_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
              sum (1..m + n)
              (\i.
                   if i <= m
                   then c1 i * v rpow n1 i
                   else c2 (i - m) * v rpow n2 (i - m)) =
              p v + q v [sufficient6] by SIMP_TAC
                [SUM_CASES;
                FINITE_NUMSEG;
                IN_NUMSEG;
                ARITH_RULE
                  `(1 <= i /\ i <= m + n) /\ i <= m <=> 1 <= i /\ i <= m`;
                ARITH_RULE
                  `(1 <= i /\ i <= m + n) /\ ~(i <= m) <=>
                                1 + m <= i /\ i <= n + m`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
              sum (1..m + n)
              (\i.
                   (if i <= m then (*) (c1 i) else (*) (c2 (i - m)))
                   (if i <= m then v rpow n1 i else v rpow n2 (i - m))) =
              p v + q v [sufficient5] by ONCE_REWRITE_TAC
                [MESON []
                   `(if p then f else g) (if p then x else y) =
                      if p then f x else g y`], sufficient6;
            qed by ONCE_REWRITE_TAC [COND_RAND], sufficient5;
          end;
        qed by REWRITE_TAC [], sufficient4;
      end;
    qed by MAP_EVERY X_GEN_TAC
      [`c2:num->real`; `n2:num->real`; `n:num`], hyp, hyp2, sufficient3;
  end;
  forall c n k.
      (forall i. 1 <= i ==> i <= k ==> c i > &0 /\ integer (n i))
      ==> (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v)
      ==> (forall c n k.
               (forall i.
                    1 <= i ==> i <= k ==> c i > &0 /\ integer (n i))
               ==> (forall v.
                        &0 < v
                        ==> sum (1..k) (\i. c i * v rpow n i) = q v)
               ==> (exists c n k.
                        (forall i.
                             1 <= i
                             ==> i <= k
                             ==> c i > &0 /\ integer (n i)) /\
                        (forall v.
                             &0 < v
                             ==> sum (1..k) (\i. c i * v rpow n i) =
                                 p v + q v))) [sufficient] by MAP_EVERY X_GEN_TAC
    [`c1:num->real`; `n1:num->real`; `m:num`], sufficient2;
qed by REWRITE_TAC [posynomial; IMP_CONJ; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let POSYNOMIAL_SUM = Miz3_inline.prove
 (`!k:A->bool p.
        FINITE k /\ (!i. i IN k ==> posynomial(\v. p v i))
        ==> posynomial (\v. sum k (p v))`,
  ("@binding:Examples/digit_serial_methods.ml:200:4:POSYNOMIAL_SUM:0", {miz|!(k:A->bool) p. (FINITE k /\ (forall i. i IN k ==> posynomial (\v. p v i))
==> posynomial (\v. sum k (p v)))
proof
  (forall p.
       (forall (i :A). (i :A) IN {} ==> posynomial (\v. p v (i :A)))
       ==> posynomial (\v. sum {} (p v))) /\
  (forall x k.
       (forall p.
            (forall (i :A). (i :A) IN k ==> posynomial (\v. p v (i :A)))
            ==> posynomial (\v. sum k (p v))) /\
       ~(x IN k) /\
       FINITE k
       ==> (forall p.
                (forall (i :A).
                     (i :A) IN x INSERT k ==> posynomial (\v. p v (i :A)))
                ==> posynomial (\v. sum (x INSERT k) (p v)))) [sufficient2] by SIMP_TAC
    [SUM_CLAUSES; POSYNOMIAL_0; POSYNOMIAL_ADD; FORALL_IN_INSERT; ETA_AX];
  forall (k :A->bool).
      FINITE (k :A->bool)
      ==> (forall p.
               (forall i. i IN (k :A->bool) ==> posynomial (\v. p v i))
               ==> posynomial (\v. sum (k :A->bool) (p v))) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let POSYNOMIAL_MUL = Miz3_inline.prove
 (`!p q. posynomial p /\ posynomial q ==> posynomial(\v. p v * q v)`,
  ("@binding:Examples/digit_serial_methods.ml:209:4:POSYNOMIAL_MUL:0", {miz|forall p q. posynomial p /\ posynomial q ==> posynomial (\v. p v * q v)
proof
  let p q be real->real;
  now [sufficient2]
    let k' k be num;
    let c' n' c n be num->real;
    assume forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i) [hyp];
    assume forall v. &0 < v ==> p v = sum (1..k) (\i. c i * v rpow n i) [hyp2];
    assume forall i. 1 <= i /\ i <= k' ==> c' i > &0 /\ integer (n' i) [hyp3];
    assume forall v. &0 < v ==> q v = sum (1..k') (\i. c' i * v rpow n' i) [hyp4];
    thus posynomial (\v. p v * q v)
    proof
      forall i j.
          (1 <= i /\ i <= k) /\ 1 <= j /\ j <= k'
          ==> posynomial (\v. (c i * v rpow n i) * c' j * v rpow n' j) [sufficient8]
      proof
        let i j be num;
        assume (1 <= i /\ i <= k) /\ 1 <= j /\ j <= k' [hyp5];
        now [sufficient15]
          assume forall i. 1 <= i /\ i <= k ==> &0 < c i /\ integer (n i) [hyp6];
          assume forall i. 1 <= i /\ i <= k' ==> &0 < c' i /\ integer (n' i) [hyp7];
          thus posynomial (\v. (c i * c' j) * &1)
          proof
            posynomial (\v. &1) /\ &0 < c i * c' j [sufficient16] by ASM_SIMP_TAC [REAL_LT_MUL; POSYNOMIAL_1], hyp6, hyp2, hyp7, hyp4, hyp5;
          qed by MATCH_MP_TAC POSYNOMIAL_CMUL, sufficient16;
        end;
        posynomial (\v. (c i * c' j) * &1) [sufficient14] by RULE_ASSUM_TAC (REWRITE_RULE [real_gt]), hyp, hyp2, hyp3, hyp4, hyp5, sufficient15;
        posynomial (\v. c i * c' j) [sufficient13] by ONCE_REWRITE_TAC [GSYM REAL_MUL_RID], sufficient14;
        posynomial (\v. c i * c' j) /\ integer (n i + n' j) [sufficient12] by ASM_SIMP_TAC [INTEGER_CLOSED], hyp, hyp2, hyp3, hyp4, hyp5, sufficient13;
        posynomial (\v. (c i * c' j) * v rpow (n i + n' j)) [sufficient11] by MATCH_MP_TAC POSYNOMIAL_VPOWMUL, sufficient12;
        exists c'' n'' k.
            (forall i. 1 <= i /\ i <= k ==> c'' i > &0 /\ integer (n'' i)) /\
            (forall v.
                 &0 < v
                 ==> sum (1..k) (\i. c'' i * v rpow n'' i) =
                     (c i * c' j) * v rpow (n i + n' j)) [sufficient10] by REWRITE_TAC [GSYM posynomial], sufficient11;
        posynomial (\v. (c i * c' j) * v rpow n i * v rpow n' j) [sufficient9] by SIMP_TAC [posynomial; GSYM RPOW_ADD], hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
      qed by ONCE_REWRITE_TAC
        [REAL_ARITH `(c * x) * (d * y):real = (c * d) * (x * y)`], sufficient9;
      forall i j.
          i IN 1..k /\ j IN 1..k'
          ==> posynomial (\v. (c i * v rpow n i) * c' j * v rpow n' j) [sufficient7] by REWRITE_TAC [IN_NUMSEG], sufficient8;
      FINITE {i,j | i IN 1..k /\ j IN 1..k'} /\
      (forall i.
           i IN {i,j | i IN 1..k /\ j IN 1..k'}
           ==> posynomial
               (\v. (\(i,j). (c i * v rpow n i) * c' j * v rpow n' j) i)) [sufficient6] by SIMP_TAC [FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG; FORALL_IN_GSPEC], hyp, hyp2, hyp3, hyp4, sufficient7;
      posynomial
      (\v.
           sum {i,j | i IN 1..k /\ j IN 1..k'}
           (\(i,j). (c i * v rpow n i) * c' j * v rpow n' j)) [sufficient5] by MATCH_MP_TAC POSYNOMIAL_SUM, sufficient6;
      posynomial
      (\v.
           sum (1..k) (\i. c i * v rpow n i) *
           sum (1..k') (\i. c' i * v rpow n' i)) [sufficient4] by SIMP_TAC [SUM_SUM_PRODUCT; FINITE_NUMSEG; REAL_MUL_SUM], hyp, hyp2, hyp3, hyp4, sufficient5;
      exists c'' n'' k''.
          (forall i. 1 <= i /\ i <= k'' ==> c'' i > &0 /\ integer (n'' i)) /\
          (forall v.
               &0 < v
               ==> sum (1..k'') (\i. c'' i * v rpow n'' i) =
                   sum (1..k) (\i. c i * v rpow n i) *
                   sum (1..k') (\i. c' i * v rpow n' i)) [sufficient3] by REWRITE_TAC [GSYM posynomial], sufficient4;
    qed by ASM_SIMP_TAC [posynomial], hyp, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists c n k.
       (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
       (forall v. &0 < v ==> p v = sum (1..k) (\i. c i * v rpow n i))) /\
  (exists c n k.
       (forall i. 1 <= i /\ i <= k ==> c i > &0 /\ integer (n i)) /\
       (forall v. &0 < v ==> q v = sum (1..k) (\i. c i * v rpow n i)))
  ==> posynomial (\v. p v * q v) [sufficient] by STRIP_TAC, sufficient2;
qed by GEN_REWRITE_TAC ((o) LAND_CONV BINOP_CONV)
  [CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL posynomial)], sufficient;
|miz}));;

let REAL_CONVEX_ON_POSYNOMIAL = Miz3_inline.prove
 (`!p. posynomial p ==> p real_convex_on {x | x > &0}`,
  ("@binding:Examples/digit_serial_methods.ml:228:4:REAL_CONVEX_ON_POSYNOMIAL:0", {miz|forall p. posynomial p ==> p real_convex_on {x | x > &0}
proof
  let p be real->real;
  now [sufficient2]
    let m be num;
    let c n be num->real;
    thus (forall i. 1 <= i /\ i <= m ==> &0 < c i /\ integer (n i)) /\
    (forall v. &0 < v ==> sum (1..m) (\i. c i * v rpow n i) = p v)
    ==> p real_convex_on {x | &0 < x}
    proof
      now [sufficient3]
        assume forall i. 1 <= i /\ i <= m ==> &0 < c i /\ integer (n i) [hyp];
        thus (forall v. &0 < v ==> sum (1..m) (\i. c i * v rpow n i) = p v)
        ==> p real_convex_on {x | &0 < x}
        proof
          forall i.
              1 <= i /\ i <= m
              ==> (\v. c i * v rpow n i) real_convex_on {x | &0 < x} [sufficient8]
          proof
            let i be num;
            assume 1 <= i /\ i <= m [hyp2];
            {x | &0 < x} SUBSET {v' | &0 < v'} /\ integer (n i) [sufficient11] by ASM SET_TAC [], hyp, hyp2;
            (\v. v rpow n i) real_convex_on {x | &0 < x} [sufficient10] by MATCH_MP_TAC REAL_CONVEX_ON_RPOW_INTEGER, sufficient11;
            &0 <= c i /\ (\v. v rpow n i) real_convex_on {x | &0 < x} [sufficient9] by ASM_SIMP_TAC [REAL_LT_IMP_LE], hyp, hyp2, sufficient10;
          qed by MATCH_MP_TAC REAL_CONVEX_LMUL, sufficient9;
          FINITE (1..m) /\
          (forall i.
               i IN 1..m
               ==> (\i v. c i * v rpow n i) i real_convex_on {x | &0 < x}) [sufficient7] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient8;
          (\v. sum (1..m) (\i. c i * v rpow n i)) real_convex_on {x | &0 < x} [sufficient6] by MATCH_MP_TAC REAL_CONVEX_ON_SUM, sufficient7;
          is_realinterval {x | &0 < x} /\
          (\v. sum (1..m) (\i. c i * v rpow n i)) real_convex_on {x | &0 < x} [sufficient5] by REWRITE_TAC [IS_REALINTERVAL_CLAUSES], sufficient6;
          (forall v.
               v IN {x | &0 < x} ==> sum (1..m) (\i. c i * v rpow n i) = p v)
          ==> p real_convex_on {x | &0 < x} [sufficient4] by MATCH_MP_TAC
            (MESON [REAL_CONVEX_ON_EQ]
               `is_realinterval s /\ f real_convex_on s
              ==> (!x. x IN s ==> f x = g x) ==> g real_convex_on s`), sufficient5;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
          [SET_RULE `&0 < v <=> v IN {x | &0 < x}`], hyp, sufficient4;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient3;
  end;
  forall c n k.
      (forall i. 1 <= i /\ i <= k ==> &0 < c i /\ integer (n i)) /\
      (forall v. &0 < v ==> sum (1..k) (\i. c i * v rpow n i) = p v)
      ==> p real_convex_on {x | &0 < x} [sufficient] by MAP_EVERY X_GEN_TAC
    [`c:num->real`; `n:num->real`; `m:num`], sufficient2;
qed by REWRITE_TAC [posynomial; LEFT_IMP_EXISTS_THM; real_gt], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The corollary.                                                            *)
(* ------------------------------------------------------------------------- *)

let COROLLARY_V_3 = Miz3_inline.prove
 (`!(V:real) (beta:num->real) (omega:num->real) (DSF:num->real->real)
    (B:num->real) (H:num->real) (v:num->real) (Tl:num->real) (Tp:num->real)
    (PSI:num->real#real->real) (psi:num->real#real->real)
    (tau:num->real->real) (taup:num->real->real).

        // Environmental assumptions including nondecreasing property
        &0 < V /\
        (!i. i >= 0 ==> beta i > &0) /\
        (!i. i >= 1 ==> (!x. abs (x - DSF i x) <= omega i)) /\
        (!i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs(Tl i))) /\
        (!i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\

        (!u. tau 0 u = u) /\
        (!i u. tau (i + 1) u =
               beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
        (!i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\

        // Computing recursively
        B 0 = &1 /\ H 0 = &0 /\ Tl 0 = V /\

        (!i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
        (!i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
        (!i. B (i + 1) = beta (i + 1) * B i) /\
        (!i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
        (!i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\

        // The extra posynomial-related assumption
        (!i p. i >= 0 /\ posynomial p
               ==> posynomial (\v. PSI i (v,p v)))

        // Hence conclude our bounds
        ==> !a b. real_interval[a,b] SUBSET {x | x > &0}
                  ==> !i u. u IN real_interval[a,b]
                            ==> tau i u <= max (tau i a) (tau i b) /\
                                taup i u <= max (taup i a) (taup i b)`,
  ("@binding:Examples/digit_serial_methods.ml:250:4:COROLLARY_V_3:0", {miz|forall V beta omega DSF B H v Tl Tp PSI psi tau taup.
    &0 < V /\
    (forall i. i >= 0 ==> beta i > &0) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    (forall i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
    (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
    (forall u. tau 0 u = u) /\
    (forall i u.
         tau (i + 1) u =
         beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
    (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
    B 0 = &1 /\
    H 0 = &0 /\
    Tl 0 = V /\
    (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
    (forall i p.
         i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v)))
    ==> (forall a b.
             real_interval [a,b] SUBSET {x | x > &0}
             ==> (forall i u.
                      u IN real_interval [a,b]
                      ==> tau i u <= max (tau i a) (tau i b) /\
                          taup i u <= max (taup i a) (taup i b)))
proof
  forall V beta omega DSF B H v Tl Tp PSI psi tau taup.
      &0 < V /\
      (forall i. &0 < beta i) /\
      (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
      (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
      (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
      (forall u. tau 0 u = u) /\
      (forall i u.
           tau (i + 1) u =
           beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
      (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
      B 0 = &1 /\
      H 0 = &0 /\
      Tl 0 = V /\
      (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
      (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
      (forall i. B (i + 1) = beta (i + 1) * B i) /\
      (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
      (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
      (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)))
      ==> (forall a b.
               real_interval [a,b] SUBSET {x | &0 < x}
               ==> (forall i u.
                        u IN real_interval [a,b]
                        ==> tau i u <= max (tau i a) (tau i b) /\
                            taup i u <= max (taup i a) (taup i b))) [sufficient]
  proof
    let V be real;
    let beta omega be num->real;
    let DSF be num->real->real;
    let B H v Tl Tp be num->real;
    let PSI psi be num->real#real->real;
    let tau taup be num->real->real;
    assume &0 < V /\
    (forall i. &0 < beta i) /\
    (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
    (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
    (forall u. tau 0 u = u) /\
    (forall i u.
         tau (i + 1) u =
         beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
    (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
    B 0 = &1 /\
    H 0 = &0 /\
    Tl 0 = V /\
    (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
    (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v))) [hyp];
    &0 < V [part] by MESON_TAC, hyp;
    forall i. &0 < beta i [part2] by MESON_TAC, hyp;
    forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i) [part3] by MESON_TAC, hyp;
    forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i)) [part4] by MESON_TAC, hyp;
    forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y) [part5] by MESON_TAC, hyp;
    forall u. tau 0 u = u [part6] by MESON_TAC, hyp;
    forall i u.
        tau (i + 1) u =
        beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) [part7] by MESON_TAC, hyp;
    forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u [part8] by MESON_TAC, hyp;
    B 0 = &1 [part9] by MESON_TAC, hyp;
    H 0 = &0 [part10] by MESON_TAC, hyp;
    Tl 0 = V [part11] by MESON_TAC, hyp;
    forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i [part12] by MESON_TAC, hyp;
    forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i) [part13] by MESON_TAC, hyp;
    forall i. B (i + 1) = beta (i + 1) * B i [part14] by MESON_TAC, hyp;
    forall i. H (i + 1) = H i + v (i + 1) / B (i + 1) [part15] by MESON_TAC, hyp;
    forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1) [part16] by MESON_TAC, hyp;
    forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)) [part17] by MESON_TAC, hyp;
    now [sufficient2]
      assume &0 <= V [hyp2];
      thus forall a b.
          real_interval [a,b] SUBSET {x | &0 < x}
          ==> (forall i u.
                   u IN real_interval [a,b]
                   ==> tau i u <= max (tau i a) (tau i b) /\
                       taup i u <= max (taup i a) (taup i b))
      proof
        let a b be real;
        assume real_interval [a,b] SUBSET {x | &0 < x} [hyp3];
        forall i. posynomial (tau i) [fact]
        proof
          posynomial (tau 0) [base2] by (GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN ASM_REWRITE_TAC [ADD1; POSYNOMIAL_V]), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3;
          now [step2]
            let i be num;
            assume posynomial (tau i) [hyp7];
            thus posynomial (tau (SUC i))
            proof
              posynomial (\x. beta (i + 1) * PSI i (x,tau i x) * tau i x) /\
              posynomial (\x. omega (i + 1)) [sufficient32]
              proof
                thus posynomial (\x. beta (i + 1) * PSI i (x,tau i x) * tau i x)
                proof
                  posynomial (\x. PSI i (x,tau i x)) /\ posynomial (\x. tau i x) [sufficient36] by ASM_SIMP_TAC [ETA_AX], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, hyp7;
                  posynomial (\x. PSI i (x,tau i x) * tau i x) [sufficient35] by MATCH_MP_TAC POSYNOMIAL_MUL, sufficient36;
                  posynomial (\x. PSI i (x,tau i x) * tau i x) /\ &0 < beta (i + 1) [sufficient34] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, hyp7, sufficient35;
                qed by MATCH_MP_TAC POSYNOMIAL_CMUL, sufficient34;
                thus posynomial (\x. omega (i + 1))
                proof
                  &0 <= omega (i + 1) [sufficient33] by ASM_MESON_TAC
                    [REAL_LE_TRANS; REAL_ABS_POS; ARITH_RULE `1 <= i + 1`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, hyp7;
                qed by MATCH_MP_TAC POSYNOMIAL_CONST, sufficient33;
              end;
              posynomial
              (\x. beta (i + 1) * PSI i (x,tau i x) * tau i x + omega (i + 1)) [sufficient31] by MATCH_MP_TAC POSYNOMIAL_ADD, sufficient32;
              posynomial (\x. tau (SUC i) x) [sufficient30] by ASM_REWRITE_TAC [ADD1; POSYNOMIAL_V], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, hyp7, sufficient31;
            qed by GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, hyp7, sufficient30;
          end;
        qed by INDUCT_TAC, base2, step2;
        forall i. posynomial (taup i) [fact2]
        proof
          posynomial (taup 0) [base]
          proof
            posynomial (\x. tau 0 x) [sufficient20] by (REWRITE_TAC [ETA_AX] THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, hyp2, hyp3, fact;
            posynomial (\x. PSI 0 (x,tau 0 x)) [sufficient19] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, sufficient20;
            posynomial (\x. &1) /\ posynomial (\x. PSI 0 (x,tau 0 x)) [sufficient18] by REWRITE_TAC [POSYNOMIAL_1], sufficient19;
            posynomial (\x. &1 + PSI 0 (x,tau 0 x)) [sufficient17] by MATCH_MP_TAC POSYNOMIAL_ADD, sufficient18;
            posynomial (\x. &1 + PSI 0 (x,tau 0 x)) /\ posynomial (tau 0) [sufficient16] by thenl_ CONJ_TAC [ALL_TAC; FIRST_X_ASSUM MATCH_ACCEPT_TAC], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, sufficient17;
            posynomial (\x. &1 + PSI 0 (x,tau 0 x)) /\ posynomial (\x. tau 0 x) [sufficient15] by REWRITE_TAC [ETA_AX], sufficient16;
            posynomial (\x. (&1 + PSI 0 (x,tau 0 x)) * tau 0 x) [sufficient14] by MATCH_MP_TAC POSYNOMIAL_MUL, sufficient15;
            posynomial (\x. taup 0 x) [sufficient13] by ONCE_ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, sufficient14;
          qed by GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, sufficient13;
          now [step]
            let i be num;
            assume posynomial (taup i) [hyp6];
            thus posynomial (taup (SUC i))
            proof
              posynomial (\x. tau (i + 1) x) [sufficient29] by (REWRITE_TAC [ETA_AX] THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, hyp2, hyp3, fact, hyp6;
              posynomial (\x. PSI (i + 1) (x,tau (i + 1) x)) [sufficient28] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, hyp6, sufficient29;
              posynomial (\x. &1) /\ posynomial (\x. PSI (i + 1) (x,tau (i + 1) x)) [sufficient27] by REWRITE_TAC [POSYNOMIAL_1], sufficient28;
              posynomial (\x. &1 + PSI (i + 1) (x,tau (i + 1) x)) [sufficient26] by MATCH_MP_TAC POSYNOMIAL_ADD, sufficient27;
              posynomial (\x. &1 + PSI (i + 1) (x,tau (i + 1) x)) /\
              posynomial (tau (i + 1)) [sufficient25] by thenl_ CONJ_TAC [ALL_TAC; FIRST_X_ASSUM MATCH_ACCEPT_TAC], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, hyp6, sufficient26;
              posynomial (\x. &1 + PSI (i + 1) (x,tau (i + 1) x)) /\
              posynomial (\x. tau (i + 1) x) [sufficient24] by REWRITE_TAC [ETA_AX], sufficient25;
              posynomial (\x. (&1 + PSI (i + 1) (x,tau (i + 1) x)) * tau (i + 1) x) [sufficient23] by MATCH_MP_TAC POSYNOMIAL_MUL, sufficient24;
              posynomial (\x. taup (i + 1) x) [sufficient22] by ONCE_ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, hyp6, sufficient23;
              posynomial (\x. taup (SUC i) x) [sufficient21] by REWRITE_TAC [ADD1], sufficient22;
            qed by GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, hyp6, sufficient21;
          end;
        qed by INDUCT_TAC, base, step;
        now [first]
          let u be real;
          let i be num;
          assume (u IN real_interval [a,b]) [hyp4];
          thus tau i u <= max (tau i a) (tau i b)
          proof
            posynomial (tau i) [sufficient7] by FIRST_X_ASSUM MATCH_ACCEPT_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, fact, fact2, hyp4;
            tau i real_convex_on {x | x > &0} [sufficient6] by MATCH_MP_TAC REAL_CONVEX_ON_POSYNOMIAL, sufficient7;
            tau i real_convex_on {x | &0 < x} [sufficient5] by REWRITE_TAC [GSYM real_gt], sufficient6;
            (tau i real_convex_on real_interval [a,b]) [sufficient4] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] REAL_CONVEX_ON_SUBSET))), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, fact2, hyp4, sufficient5;
            (tau i real_convex_on real_interval [a,b] /\ u IN real_interval [a,b]) [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, fact2, hyp4, sufficient4;
          qed by MATCH_MP_TAC REAL_CONVEX_LOWER_REAL_INTERVAL, sufficient3;
        end;
        now [second]
          let u be real;
          let i be num;
          assume (u IN real_interval [a,b]) [hyp5];
          thus taup i u <= max (taup i a) (taup i b)
          proof
            posynomial (taup i) [sufficient12] by FIRST_X_ASSUM MATCH_ACCEPT_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, fact, fact2, hyp5;
            taup i real_convex_on {x | x > &0} [sufficient11] by MATCH_MP_TAC REAL_CONVEX_ON_POSYNOMIAL, sufficient12;
            taup i real_convex_on {x | &0 < x} [sufficient10] by REWRITE_TAC [GSYM real_gt], sufficient11;
            (taup i real_convex_on real_interval [a,b]) [sufficient9] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] REAL_CONVEX_ON_SUBSET))), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, fact2, hyp5, sufficient10;
            (taup i real_convex_on real_interval [a,b] /\ u IN real_interval [a,b]) [sufficient8] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, fact2, hyp5, sufficient9;
          qed by MATCH_MP_TAC REAL_CONVEX_LOWER_REAL_INTERVAL, sufficient8;
        end;
      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, hyp3, fact, fact2, first, second;
    end;
  qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, sufficient2;
qed by REWRITE_TAC [real_gt; real_ge; GT; GE; LE_0], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Add the other clauses to the corollary.                                   *)
(* ------------------------------------------------------------------------- *)

let FULL_COROLLARY = Miz3_inline.prove
 (`!(V:real) (beta:num->real) (omega:num->real) (DSF:num->real->real)
    (B:num->real) (H:num->real) (v:num->real) (Tl:num->real) (Tp:num->real)
    (PSI:num->real#real->real) (psi:num->real#real->real)
    (tau:num->real->real) (taup:num->real->real).

        // Not stated explicitly in the theorem itself but higher up.
        &0 < V /\

        // Environmental assumptions including nondecreasing property
        (!i. i >= 0 ==> beta i > &0) /\
        (!i. i >= 1 ==> (!x. abs (x - DSF i x) <= omega i)) /\
        (!i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs(Tl i))) /\
        (!i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\

        (!u. tau 0 u = u) /\
        (!i u. tau (i + 1) u =
               beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
        (!i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\

        // Computing recursively
        B 0 = &1 /\ H 0 = &0 /\ Tl 0 = V /\

        (!i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
        (!i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
        (!i. B (i + 1) = beta (i + 1) * B i) /\
        (!i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
        (!i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\

        // The extra posynomial-related assumption
        (!i p. i >= 0 /\ posynomial p
               ==> posynomial (\v. PSI i (v,p v)))

        // Hence conclude invariant and all bounds.
        ==> (!i. V = H i + Tl i / B i) /\
            (!i. abs(Tl i) <= tau i V) /\
            (!i. abs(Tp i) <= taup i V) /\
            (!a b. real_interval[a,b] SUBSET {x | x > &0}
                   ==> !i u. u IN real_interval[a,b]
                             ==> tau i u <= max (tau i a) (tau i b) /\
                                 taup i u <= max (taup i a) (taup i b))`,
  ("@binding:Examples/digit_serial_methods.ml:320:4:FULL_COROLLARY:0", {miz|forall V beta omega DSF B H v Tl Tp PSI psi tau taup.
    &0 < V /\
    (forall i. i >= 0 ==> beta i > &0) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    (forall i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
    (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
    (forall u. tau 0 u = u) /\
    (forall i u.
         tau (i + 1) u =
         beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
    (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
    B 0 = &1 /\
    H 0 = &0 /\
    Tl 0 = V /\
    (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
    (forall i p.
         i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v)))
    ==> (forall i. V = H i + Tl i / B i) /\
        (forall i. abs (Tl i) <= tau i V) /\
        (forall i. abs (Tp i) <= taup i V) /\
        (forall a b.
             real_interval [a,b] SUBSET {x | x > &0}
             ==> (forall i u.
                      u IN real_interval [a,b]
                      ==> tau i u <= max (tau i a) (tau i b) /\
                          taup i u <= max (taup i a) (taup i b)))
proof
  forall V beta omega DSF B H v Tl Tp PSI psi tau taup.
      &0 < V /\
      (forall i. &0 < beta i) /\
      (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
      (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
      (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
      (forall u. tau 0 u = u) /\
      (forall i u.
           tau (i + 1) u =
           beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
      (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
      B 0 = &1 /\
      H 0 = &0 /\
      Tl 0 = V /\
      (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
      (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
      (forall i. B (i + 1) = beta (i + 1) * B i) /\
      (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
      (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
      (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)))
      ==> (forall i. V = H i + Tl i / B i) /\
          (forall i. abs (Tl i) <= tau i V) /\
          (forall i. abs (Tp i) <= taup i V) /\
          (forall a b.
               real_interval [a,b] SUBSET {x | &0 < x}
               ==> (forall i u.
                        u IN real_interval [a,b]
                        ==> tau i u <= max (tau i a) (tau i b) /\
                            taup i u <= max (taup i a) (taup i b))) [sufficient]
  proof
    let V be real;
    let beta omega be num->real;
    let DSF be num->real->real;
    let B H v Tl Tp be num->real;
    let PSI psi be num->real#real->real;
    let tau taup be num->real->real;
    assume &0 < V /\
    (forall i. &0 < beta i) /\
    (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
    (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
    (forall u. tau 0 u = u) /\
    (forall i u.
         tau (i + 1) u =
         beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
    (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
    B 0 = &1 /\
    H 0 = &0 /\
    Tl 0 = V /\
    (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
    (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v))) [hyp];
    &0 < V [part] by MESON_TAC, hyp;
    forall i. &0 < beta i [part2] by MESON_TAC, hyp;
    forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i) [part3] by MESON_TAC, hyp;
    forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i)) [part4] by MESON_TAC, hyp;
    forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y) [part5] by MESON_TAC, hyp;
    forall u. tau 0 u = u [part6] by MESON_TAC, hyp;
    forall i u.
        tau (i + 1) u =
        beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) [part7] by MESON_TAC, hyp;
    forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u [part8] by MESON_TAC, hyp;
    B 0 = &1 [part9] by MESON_TAC, hyp;
    H 0 = &0 [part10] by MESON_TAC, hyp;
    Tl 0 = V [part11] by MESON_TAC, hyp;
    forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i [part12] by MESON_TAC, hyp;
    forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i) [part13] by MESON_TAC, hyp;
    forall i. B (i + 1) = beta (i + 1) * B i [part14] by MESON_TAC, hyp;
    forall i. H (i + 1) = H i + v (i + 1) / B (i + 1) [part15] by MESON_TAC, hyp;
    forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1) [part16] by MESON_TAC, hyp;
    forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)) [part17] by MESON_TAC, hyp;
    now [sufficient2]
      assume &0 <= V [hyp2];
      thus (forall i. V = H i + Tl i / B i) /\
      (forall i. abs (Tl i) <= tau i V) /\
      (forall i. abs (Tp i) <= taup i V) /\
      (forall a b.
           real_interval [a,b] SUBSET {x | &0 < x}
           ==> (forall i u.
                    u IN real_interval [a,b]
                    ==> tau i u <= max (tau i a) (tau i b) /\
                        taup i u <= max (taup i a) (taup i b)))
      proof
        ((forall i. V = H i + Tl i / B i) /\
         (forall i. abs (Tl i) <= tau i V) /\
         (forall i. abs (Tp i) <= taup i V)) /\
        (forall a b.
             real_interval [a,b] SUBSET {x | &0 < x}
             ==> (forall i u.
                      u IN real_interval [a,b]
                      ==> tau i u <= max (tau i a) (tau i b) /\
                          taup i u <= max (taup i a) (taup i b))) [sufficient3]
        proof
          thus (forall i. V = H i + Tl i / B i) /\
          (forall i. abs (Tl i) <= tau i V) /\
          (forall i. abs (Tp i) <= taup i V)
          proof
            &0 <= V /\
            (forall i. beta i > &0) /\
            (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
            (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
            (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
            (forall u. tau 0 u = u) /\
            (forall i u.
                 tau (i + 1) u =
                 beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
            (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
            B 0 = &1 /\
            H 0 = &0 /\
            Tl 0 = V /\
            (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
            (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
            (forall i. B (i + 1) = beta (i + 1) * B i) /\
            (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
            (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) [sufficient7] by ASM_REWRITE_TAC [real_gt], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2;
            exists beta omega DSF v PSI psi.
                &0 <= V /\
                (forall i. beta i > &0) /\
                (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                (forall i. abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
                (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
                (forall u. tau 0 u = u) /\
                (forall i u.
                     tau (i + 1) u =
                     beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                B 0 = &1 /\
                H 0 = &0 /\
                Tl 0 = V /\
                (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
                (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                (forall i. B (i + 1) = beta (i + 1) * B i) /\
                (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) [sufficient6] by MAP_EVERY EXISTS_TAC
              [`beta:num->real`;
              `omega:num->real`;
              `DSF:num->real->real`;
              `v:num->real`;
              `PSI:num->real#real->real`;
              `psi:num->real#real->real`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, sufficient7;
          qed by MATCH_MP_TAC (REWRITE_RULE [GE; LE_0] THEOREM_V_1), sufficient6;
          thus forall a b.
              real_interval [a,b] SUBSET {x | &0 < x}
              ==> (forall i u.
                       u IN real_interval [a,b]
                       ==> tau i u <= max (tau i a) (tau i b) /\
                           taup i u <= max (taup i a) (taup i b))
          proof
            &0 < V /\
            (forall i. i >= 0 ==> &0 < beta i) /\
            (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
            (forall i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
            (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
            (forall u. tau 0 u = u) /\
            (forall i u.
                 tau (i + 1) u =
                 beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
            (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
            B 0 = &1 /\
            H 0 = &0 /\
            Tl 0 = V /\
            (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
            (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
            (forall i. B (i + 1) = beta (i + 1) * B i) /\
            (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
            (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
            (forall i p. i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v))) [sufficient5] by ASM_REWRITE_TAC [GE; LE_0], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2;
            exists V beta omega DSF B H v Tl Tp PSI psi.
                &0 < V /\
                (forall i. i >= 0 ==> &0 < beta i) /\
                (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                (forall i. i >= 0 ==> abs (psi i (V,Tl i)) <= PSI i (V,abs (Tl i))) /\
                (forall i x y. &0 <= x /\ x <= y ==> PSI i (V,x) <= PSI i (V,y)) /\
                (forall u. tau 0 u = u) /\
                (forall i u.
                     tau (i + 1) u =
                     beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                B 0 = &1 /\
                H 0 = &0 /\
                Tl 0 = V /\
                (forall i. Tp i = (&1 + psi i (V,Tl i)) * Tl i) /\
                (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                (forall i. B (i + 1) = beta (i + 1) * B i) /\
                (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                (forall i p.
                     i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v))) [sufficient4] by MAP_EVERY EXISTS_TAC
              [`V:real`;
              `beta:num->real`;
              `omega:num->real`;
              `DSF:num->real->real`;
              `B:num->real`;
              `H:num->real`;
              `v:num->real`;
              `Tl:num->real`;
              `Tp:num->real`;
              `PSI:num->real#real->real`;
              `psi:num->real#real->real`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, hyp2, sufficient5;
          qed by MATCH_MP_TAC (REWRITE_RULE [real_gt] COROLLARY_V_3), sufficient4;
        end;
      qed by ONCE_REWRITE_TAC
        [TAUT `p /\ q /\ r /\ s <=> (p /\ q /\ r) /\ s`], sufficient3;
    end;
  qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_LE)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, sufficient2;
qed by REWRITE_TAC [real_gt; real_ge; GT; GE; LE_0], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Instantiations for division and square root.                              *)
(* ------------------------------------------------------------------------- *)

let BOUND_THEOREM_DIV = Miz3_inline.prove
 (`!beta Sigma omega B DSF H R Tp X Y g sigma v.
        (!i. i >= 0 ==> beta i > &0) /\
        &1 / &2 <= X /\ X < &1 /\
        &1 <= Y /\ Y < &2 /\
        (!y. &1 <= y /\ y < &2
             ==> g y = (&1 + sigma y) / y /\ abs(sigma y) <= Sigma) /\
        (!i. i >= 1 ==> (!x. abs (x - DSF i x) <= omega i)) /\
        B 0 = &1 /\ H 0 = &0 /\ R 0 = X /\
        (!i. Tp i = g(Y) * R i) /\
        (!i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
        (!i. B (i + 1) = beta (i + 1) * B i) /\
        (!i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
        (!i. R (i + 1) = beta (i + 1) * R i -  v(i + 1) * Y)
        ==> ?tau. (!u. tau 0 u = u) /\
                  (!i u. tau (i + 1) u =
                         beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                  (!i. abs(X / Y - H i)
                       <= max (tau i (&1 / &4)) (tau i (&1)) / B i)`,
  ("@binding:Examples/digit_serial_methods.ml:385:4:BOUND_THEOREM_DIV:0", {miz|forall beta Sigma omega B DSF H R Tp X Y g sigma v.
    (forall i. i >= 0 ==> beta i > &0) /\
    &1 / &2 <= X /\
    X < &1 /\
    &1 <= Y /\
    Y < &2 /\
    (forall y.
         &1 <= y /\ y < &2
         ==> g y = (&1 + sigma y) / y /\ abs (sigma y) <= Sigma) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X /\
    (forall i. Tp i = g Y * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. R (i + 1) = beta (i + 1) * R i - v (i + 1) * Y)
    ==> (exists tau.
             (forall u. tau 0 u = u) /\
             (forall i u.
                  tau (i + 1) u =
                  beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
             (forall i.
                  abs (X / Y - H i) <=
                  max (tau i (&1 / &4)) (tau i (&1)) / B i))
proof
  let beta be num->real;
  let Sigma be real;
  let omega B be num->real;
  let DSF be num->real->real;
  let H R Tp be num->real;
  let X Y be real;
  let g sigma be real->real;
  let v be num->real;
  (forall i. &0 < beta i) /\
  &1 / &2 <= X /\
  X < &1 /\
  &1 <= Y /\
  Y < &2 /\
  (forall y.
       &1 <= y /\ y < &2
       ==> g y = (&1 + sigma y) / y /\ abs (sigma y) <= Sigma) /\
  (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
  B 0 = &1 /\
  H 0 = &0 /\
  R 0 = X /\
  (forall i. Tp i = g Y * R i) /\
  (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
  (forall i. B (i + 1) = beta (i + 1) * B i) /\
  (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
  (forall i. R (i + 1) = beta (i + 1) * R i - v (i + 1) * Y)
  ==> (exists tau.
           (forall u. tau 0 u = u) /\
           (forall i u.
                tau (i + 1) u =
                beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
           (forall i.
                abs (X / Y - H i) <=
                max (tau i (&1 / &4)) (tau i (&1)) / B i)) [sufficient]
  proof
    assume (forall i. &0 < beta i) /\
    &1 / &2 <= X /\
    X < &1 /\
    &1 <= Y /\
    Y < &2 /\
    (forall y.
         &1 <= y /\ y < &2
         ==> g y = (&1 + sigma y) / y /\ abs (sigma y) <= Sigma) /\
    (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X /\
    (forall i. Tp i = g Y * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. R (i + 1) = beta (i + 1) * R i - v (i + 1) * Y) [hyp];
    forall i. &0 < beta i [part] by MESON_TAC, hyp;
    &1 / &2 <= X [part2] by MESON_TAC, hyp;
    X < &1 [part3] by MESON_TAC, hyp;
    &1 <= Y [part4] by MESON_TAC, hyp;
    Y < &2 [part5] by MESON_TAC, hyp;
    forall y.
        &1 <= y /\ y < &2
        ==> g y = (&1 + sigma y) / y /\ abs (sigma y) <= Sigma [part6] by MESON_TAC, hyp;
    forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i) [part7] by MESON_TAC, hyp;
    B 0 = &1 [part8] by MESON_TAC, hyp;
    H 0 = &0 [part9] by MESON_TAC, hyp;
    R 0 = X [part10] by MESON_TAC, hyp;
    forall i. Tp i = g Y * R i [part11] by MESON_TAC, hyp;
    forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i) [part12] by MESON_TAC, hyp;
    forall i. B (i + 1) = beta (i + 1) * B i [part13] by MESON_TAC, hyp;
    forall i. H (i + 1) = H i + v (i + 1) / B (i + 1) [part14] by MESON_TAC, hyp;
    forall i. R (i + 1) = beta (i + 1) * R i - v (i + 1) * Y [part15] by MESON_TAC, hyp;
    &0 <= Sigma [fact]
    proof
      &1 <= &1 /\ &1 < &2
      ==> g (&1) = (&1 + sigma (&1)) / &1 /\ abs (sigma (&1)) <= Sigma [fact5] by SPEC `&1:real`, part6;
      (&1 <= &1 /\ &1 < &2
       ==> g (&1) = (&1 + sigma (&1)) / &1 /\ abs (sigma (&1)) <= Sigma)
      ==> &0 <= Sigma [sufficient29] by REAL_ARITH_TAC, part, part2, part3, part4, part5, part7, part8, part9, part10, part11, part12, part13, part14, part15;
    qed by MATCH_MP_TAC, sufficient29, fact5;
    forall i. &0 < B i [fact2]
    proof
      &0 < B 0 [base2] by ASM_SIMP_TAC [REAL_LT_MUL; ADD1; REAL_LT_01], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact;
      now [step2]
        let i be num;
        assume &0 < B i [hyp12];
        thus &0 < B (SUC i) by ASM_SIMP_TAC [REAL_LT_MUL; ADD1; REAL_LT_01], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, hyp12;
      end;
    qed by INDUCT_TAC, base2, step2;
    &0 < X /\ &0 < Y [first] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2;
    now [second]
      assume &0 < X [hyp2];
      assume &0 < Y [hyp3];
      thus exists tau.
          (forall u. tau 0 u = u) /\
          (forall i u.
               tau (i + 1) u = beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
          (forall i.
               abs (X / Y - H i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i)
      proof
        &0 < X / Y [fact3] by ASM_MESON_TAC [REAL_LT_DIV], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3;
        now [sufficient2]
          let psi PSI be num->real#real->real;
          assume (\i (u,t). Sigma) = PSI [hyp4];
          assume (\i (u,t). sigma Y) = psi [hyp5];
          thus exists tau.
              (forall u. tau 0 u = u) /\
              (forall i u.
                   tau (i + 1) u = beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
              (forall i.
                   abs (X / Y - H i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i)
          proof
            now [sufficient3]
              let tau be num->real->real;
              assume forall u. tau 0 u = u [hyp6];
              assume forall i u.
                  tau (i + 1) u =
                  beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) [hyp7];
              thus exists tau.
                  (forall u. tau 0 u = u) /\
                  (forall i u.
                       tau (i + 1) u = beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                  (forall i.
                       abs (X / Y - H i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i)
              proof
                now [sufficient4]
                  let Tl be num->real;
                  assume Tl 0 = X / Y [hyp8];
                  assume forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1) [hyp9];
                  thus exists tau.
                      (forall u. tau 0 u = u) /\
                      (forall i u.
                           tau (i + 1) u = beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                      (forall i.
                           abs (X / Y - H i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i)
                  proof
                    set taup = \i u. (&1 + PSI i (u,tau i u)) * tau i u [definition];
                    (\i u. (&1 + PSI i (u,tau i u)) * tau i u) = taup [fold] by SYM, definition;
                    &0 < X / Y /\
                    (forall i. &0 < beta i) /\
                    (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                    (forall i. abs (psi i (X / Y,Tl i)) <= PSI i (X / Y,abs (Tl i))) /\
                    (forall i x y.
                         &0 <= x /\ x <= y ==> PSI i (X / Y,x) <= PSI i (X / Y,y)) /\
                    (forall u. tau 0 u = u) /\
                    (forall i u.
                         tau (i + 1) u =
                         beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                    (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                    B 0 = &1 /\
                    H 0 = &0 /\
                    Tl 0 = X / Y /\
                    (forall i. Tp i = (&1 + psi i (X / Y,Tl i)) * Tl i) /\
                    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                    (forall i. B (i + 1) = beta (i + 1) * B i) /\
                    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                    (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                    (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v))) [first2]
                    proof
                      forall i. abs (psi i (X / Y,Tl i)) <= PSI i (X / Y,abs (Tl i)) [branch]
                      proof
                        let i be num;
                        abs (sigma Y) <= Sigma [sufficient8] by ASM_SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
                        abs ((\(u,t). sigma Y) (X / Y,Tl i)) <=
                        (\(u,t). Sigma) (X / Y,abs (Tl i)) [sufficient7] by REWRITE_TAC [], sufficient8;
                      qed by MAP_EVERY EXPAND_TAC ["PSI"; "psi"], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient7;
                      forall i x y. &0 <= x /\ x <= y ==> PSI i (X / Y,x) <= PSI i (X / Y,y) [branch2] by (EXPAND_TAC "PSI" THEN REWRITE_TAC [REAL_LE_REFL]), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
                      forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u [branch3] by (EXPAND_TAC "taup" THEN REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
                      forall i. Tp i = (&1 + psi i (X / Y,Tl i)) * Tl i [branch4]
                      proof
                        let i be num;
                        R 0 = Tl 0 * Y [base] by ASM_SIMP_TAC [ADD1; REAL_DIV_RMUL; REAL_LT_IMP_NZ], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
                        now [step]
                          let j be num;
                          assume R j = Tl j * Y [hyp10];
                          thus R (SUC j) = Tl (SUC j) * Y by (ASM_SIMP_TAC [ADD1; REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10;
                        end;
                        forall j. R j = Tl j * Y [sufficient16] by INDUCT_TAC, base, step;
                        R i = Tl i * Y [sufficient15] by SPEC_TAC (`i:num`, `j:num`), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient16;
                        R i / Y = Tl i [sufficient14] by ASM_SIMP_TAC [REAL_EQ_LDIV_EQ], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient15;
                        (&1 + sigma Y) * R i / Y = (&1 + sigma Y) * Tl i [sufficient13] by AP_TERM_TAC, sufficient14;
                        (&1 + sigma Y) / Y * R i = (&1 + sigma Y) * Tl i [sufficient12] by REWRITE_TAC [REAL_ARITH `a / b * c:real = a * c / b`], sufficient13;
                        g Y * R i = (&1 + sigma Y) * Tl i [sufficient11] by ASM_SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient12;
                        g Y * R i = (&1 + (\(u,t). sigma Y) (X / Y,Tl i)) * Tl i [sufficient10] by REWRITE_TAC [], sufficient11;
                        g Y * R i = (&1 + psi i (X / Y,Tl i)) * Tl i [sufficient9] by EXPAND_TAC "psi", part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient10;
                      qed by FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th]), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient9;
                      forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)) [branch5]
                      proof
                        (((!) :(num->bool)->bool)
                         (\(i :num).
                          (((!) :((real->real)->bool)->bool)
                           (\(p :real->real).
                            ((((==>) :bool->bool->bool)
                              ((posynomial :(real->real)->bool) (p :real->real)))
                             ((posynomial :(real->real)->bool)
                              (\(v :real).
                               (((GABS :((real#real->real)->bool)->real#real->real)
                                 (\(f :real#real->real).
                                  (((!) :(real->bool)->bool)
                                   (\(u :real).
                                    (((!) :(real->bool)->bool)
                                     (\(t :real).
                                      (((GEQ :real->real->bool)
                                        ((f :real#real->real)
                                         ((((,) :real->real->real#real) (u :real)) (t :real))))
                                       (Sigma :real))))))))
                                ((((,) :real->real->real#real) (v :real))
                                 ((p :real->real) (v :real))))))))))) [sufficient17] by (REWRITE_TAC [] THEN ASM_SIMP_TAC [POSYNOMIAL_CONST]), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
                      qed by EXPAND_TAC "PSI", part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient17;
                    qed by REPEAT CONJ_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, fact3, part, part7, branch, branch2, hyp6, hyp7, branch3, part8, part9, hyp8, branch4, part12, part13, part14, hyp9, branch5;
                    (forall i. X / Y = H i + Tl i / B i) /\
                    (forall i. abs (Tl i) <= tau i (X / Y)) /\
                    (forall i. abs (Tp i) <= taup i (X / Y)) /\
                    (forall a b.
                         real_interval [a,b] SUBSET {x | &0 < x}
                         ==> (forall i u.
                                  u IN real_interval [a,b]
                                  ==> tau i u <= max (tau i a) (tau i b) /\
                                      taup i u <= max (taup i a) (taup i b)))
                    ==> (exists tau.
                             (forall u. tau 0 u = u) /\
                             (forall i u.
                                  tau (i + 1) u =
                                  beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                             (forall i.
                                  abs (X / Y - H i) <=
                                  max (tau i (&1 / &4)) (tau i (&1)) / B i)) [second2]
                    proof
                      assume (forall i. X / Y = H i + Tl i / B i) /\
                      (forall i. abs (Tl i) <= tau i (X / Y)) /\
                      (forall i. abs (Tp i) <= taup i (X / Y)) /\
                      (forall a b.
                           real_interval [a,b] SUBSET {x | &0 < x}
                           ==> (forall i u.
                                    u IN real_interval [a,b]
                                    ==> tau i u <= max (tau i a) (tau i b) /\
                                        taup i u <= max (taup i a) (taup i b))) [hyp11];
                      forall i. X / Y = H i + Tl i / B i [part16] by MESON_TAC, hyp11;
                      forall i. abs (Tl i) <= tau i (X / Y) [part17] by MESON_TAC, hyp11;
                      forall i. abs (Tp i) <= taup i (X / Y) [part18] by MESON_TAC, hyp11;
                      forall a b.
                          real_interval [a,b] SUBSET {x | &0 < x}
                          ==> (forall i u.
                                   u IN real_interval [a,b]
                                   ==> tau i u <= max (tau i a) (tau i b) /\
                                       taup i u <= max (taup i a) (taup i b)) [part19] by MESON_TAC, hyp11;
                      (forall i u.
                           beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) =
                           beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                      (forall i.
                           abs (Tl i / B i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i) [sufficient19]
                      proof
                        thus forall i u.
                            beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) =
                            beta (i + 1) * Sigma * tau i u + omega (i + 1) by (EXPAND_TAC "PSI" THEN REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, part19;
                        thus forall i. abs (Tl i / B i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i
                        proof
                          forall i. abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [sufficient20]
                          proof
                            let i be num;
                            real_interval [&1 / &4,&1] SUBSET {x | &0 < x}
                            ==> (forall i u.
                                     u IN real_interval [&1 / &4,&1]
                                     ==> tau i u <= max (tau i (&1 / &4)) (tau i (&1)) /\
                                         taup i u <= max (taup i (&1 / &4)) (taup i (&1))) [fact4] by SPECL [`&1 / &4`; `&1`], part19;
                            forall x. &1 / &4 <= x /\ x <= &1 ==> &0 < x [first3] by REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                            (forall i u.
                                 &1 / &4 <= u /\ u <= &1
                                 ==> tau i u <= max (tau i (&1 / &4)) (tau i (&1)) /\
                                     taup i u <= max (taup i (&1 / &4)) (taup i (&1)))
                            ==> abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [second3]
                            proof
                              &1 / &4 <= X / Y /\ X / Y <= &1 [first4]
                              proof
                                &1 / &2 * inv (&2) <= X * inv Y /\ X * inv Y <= &1 * inv (&1) [sufficient24]
                                proof
                                  thus &1 / &2 * inv (&2) <= X * inv Y
                                  proof
                                    &0 <= &1 / &2 [branch10] by ASM_REAL_ARITH_TAC;
                                    &0 <= inv (&2) [branch11] by (REWRITE_TAC [REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    inv (&2) <= inv Y [branch12]
                                    proof
                                      &0 < Y /\ Y <= &2 [sufficient28] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    qed by TRY (MATCH_MP_TAC REAL_LE_INV2), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, sufficient28;
                                    &0 <= &1 / &2 /\ &1 / &2 <= X /\ &0 <= inv (&2) /\ inv (&2) <= inv Y [sufficient27] by REPEAT CONJ_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, branch10, part2, branch11, branch12;
                                  qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient27;
                                  thus X * inv Y <= &1 * inv (&1)
                                  proof
                                    &0 <= X [branch6] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    X <= &1 [branch7] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    &0 <= inv Y [branch8] by (REWRITE_TAC [REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    inv Y <= inv (&1) [branch9]
                                    proof
                                      &0 < &1 /\ &1 <= Y [sufficient26] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                                    qed by TRY (MATCH_MP_TAC REAL_LE_INV2), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, sufficient26;
                                    &0 <= X /\ X <= &1 /\ &0 <= inv Y /\ inv Y <= inv (&1) [sufficient25] by REPEAT CONJ_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, branch6, branch7, branch8, branch9;
                                  qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient25;
                                end;
                              qed by REWRITE_TAC
                                [REAL_ARITH
                                   `&1 / &4 <= X / Y /\ X / Y <= &1 <=>
                                    &1 / &2 * inv(&2) <= X * inv Y /\ X * inv Y <= &1 * inv(&1)`], sufficient24;
                              tau i (X / Y) <= max (tau i (&1 / &4)) (tau i (&1)) /\
                              taup i (X / Y) <= max (taup i (&1 / &4)) (taup i (&1))
                              ==> abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [second4] by ASM_MESON_TAC [REAL_LE_TRANS], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18;
                              (&1 / &4 <= X / Y /\ X / Y <= &1
                               ==> tau i (X / Y) <= max (tau i (&1 / &4)) (tau i (&1)) /\
                                   taup i (X / Y) <= max (taup i (&1 / &4)) (taup i (&1)))
                              ==> abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [sufficient23] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, first4, second4;
                            qed by DISCH_THEN ((o) MP_TAC (SPECL [`i:num`; `X / Y:real`])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, sufficient23;
                            ((forall x. &1 / &4 <= x /\ x <= &1 ==> &0 < x)
                             ==> (forall i u.
                                      &1 / &4 <= u /\ u <= &1
                                      ==> tau i u <= max (tau i (&1 / &4)) (tau i (&1)) /\
                                          taup i u <= max (taup i (&1 / &4)) (taup i (&1))))
                            ==> abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [sufficient22] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, first3, second3;
                            (real_interval [&1 / &4,&1] SUBSET {x | &0 < x}
                             ==> (forall i u.
                                      u IN real_interval [&1 / &4,&1]
                                      ==> tau i u <= max (tau i (&1 / &4)) (tau i (&1)) /\
                                          taup i u <= max (taup i (&1 / &4)) (taup i (&1))))
                            ==> abs (Tl i) <= max (tau i (&1 / &4)) (tau i (&1)) [sufficient21] by REWRITE_TAC [SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM], sufficient22;
                          qed by MATCH_MP_TAC, sufficient21, fact4;
                        qed by ASM_SIMP_TAC
                          [REAL_ABS_DIV;
                          REAL_LE_DIV2_EQ;
                          REAL_ARITH `&0 < b ==> abs b = b`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, part19, sufficient20;
                      end;
                      (forall u. tau 0 u = u) /\
                      (forall i u.
                           tau (i + 1) u = beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                      (forall i.
                           abs (X / Y - H i) <= max (tau i (&1 / &4)) (tau i (&1)) / B i) [sufficient18] by ASM_REWRITE_TAC [REAL_ADD_SUB], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, part19, sufficient19;
                    qed by EXISTS_TAC `tau:num->real->real`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, part16, part17, part18, part19, sufficient18;
                    (&0 < X / Y /\
                     (forall i. &0 < beta i) /\
                     (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                     (forall i. abs (psi i (X / Y,Tl i)) <= PSI i (X / Y,abs (Tl i))) /\
                     (forall i x y.
                          &0 <= x /\ x <= y ==> PSI i (X / Y,x) <= PSI i (X / Y,y)) /\
                     (forall u. tau 0 u = u) /\
                     (forall i u.
                          tau (i + 1) u =
                          beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                     (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                     B 0 = &1 /\
                     H 0 = &0 /\
                     Tl 0 = X / Y /\
                     (forall i. Tp i = (&1 + psi i (X / Y,Tl i)) * Tl i) /\
                     (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                     (forall i. B (i + 1) = beta (i + 1) * B i) /\
                     (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                     (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                     (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)))
                     ==> (forall i. X / Y = H i + Tl i / B i) /\
                         (forall i. abs (Tl i) <= tau i (X / Y)) /\
                         (forall i. abs (Tp i) <= taup i (X / Y)) /\
                         (forall a b.
                              real_interval [a,b] SUBSET {x | &0 < x}
                              ==> (forall i u.
                                       u IN real_interval [a,b]
                                       ==> tau i u <= max (tau i a) (tau i b) /\
                                           taup i u <= max (taup i a) (taup i b))))
                    ==> (exists tau.
                             (forall u. tau 0 u = u) /\
                             (forall i u.
                                  tau (i + 1) u =
                                  beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                             (forall i.
                                  abs (X / Y - H i) <=
                                  max (tau i (&1 / &4)) (tau i (&1)) / B i)) [sufficient6] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, first2, second2;
                    (&0 < X / Y /\
                     (forall i. i >= 0 ==> beta i > &0) /\
                     (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                     (forall i.
                          i >= 0 ==> abs (psi i (X / Y,Tl i)) <= PSI i (X / Y,abs (Tl i))) /\
                     (forall i x y.
                          &0 <= x /\ x <= y ==> PSI i (X / Y,x) <= PSI i (X / Y,y)) /\
                     (forall u. tau 0 u = u) /\
                     (forall i u.
                          tau (i + 1) u =
                          beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                     (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                     B 0 = &1 /\
                     H 0 = &0 /\
                     Tl 0 = X / Y /\
                     (forall i. Tp i = (&1 + psi i (X / Y,Tl i)) * Tl i) /\
                     (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                     (forall i. B (i + 1) = beta (i + 1) * B i) /\
                     (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                     (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                     (forall i p.
                          i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v)))
                     ==> (forall i. X / Y = H i + Tl i / B i) /\
                         (forall i. abs (Tl i) <= tau i (X / Y)) /\
                         (forall i. abs (Tp i) <= taup i (X / Y)) /\
                         (forall a b.
                              real_interval [a,b] SUBSET {x | x > &0}
                              ==> (forall i u.
                                       u IN real_interval [a,b]
                                       ==> tau i u <= max (tau i a) (tau i b) /\
                                           taup i u <= max (taup i a) (taup i b))))
                    ==> (exists tau.
                             (forall u. tau 0 u = u) /\
                             (forall i u.
                                  tau (i + 1) u =
                                  beta (i + 1) * Sigma * tau i u + omega (i + 1)) /\
                             (forall i.
                                  abs (X / Y - H i) <=
                                  max (tau i (&1 / &4)) (tau i (&1)) / B i)) [sufficient5] by REWRITE_TAC [GE; LE_0; real_gt], sufficient6;
                  qed by MP_TAC
                    (ISPECL
                       [`X / Y:real`;
                       `beta:num->real`;
                       `omega:num->real`;
                       `DSF:num->real->real`;
                       `B:num->real`;
                       `H:num->real`;
                       `v:num->real`;
                       `Tl:num->real`;
                       `Tp:num->real`;
                       `PSI:num->real#real->real`;
                       `psi:num->real#real->real`;
                       `tau:num->real->real`;
                       `taup:num->real->real`] FULL_COROLLARY), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient5;
                end;
              qed by (o)
                (X_CHOOSE_THEN `Tl:num->real`
                   ((o) STRIP_ASSUME_TAC (REWRITE_RULE [ADD1])))
                (prove_recursive_functions_exist num_RECURSION)
                `Tl 0 :real = X / Y /\
                  !i. Tl (SUC i) = beta (i + 1) * Tl i - v (i + 1)`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, hyp6, hyp7, sufficient4;
            end;
          qed by (o)
            (X_CHOOSE_THEN `tau:num->real->real`
               ((o) STRIP_ASSUME_TAC (REWRITE_RULE [ADD1])))
            (prove_recursive_functions_exist num_RECURSION)
            `(!u:real. tau 0 u = u) /\
               (!i u. tau (SUC i) u =
                      beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1))`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, hyp4, hyp5, sufficient3;
        end;
      qed by MAP_EVERY ABBREV_TAC
        [`PSI:num->real#real->real = \i (u,t). Sigma`;
        `psi:num->real#real->real = \i (u,t). sigma(Y:real)`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, hyp2, hyp3, fact3, sufficient2;
    end;
  qed by SUBGOAL_THEN `&0 < X /\ &0 < Y` STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, fact, fact2, first, second;
qed by REWRITE_TAC [GE; LE_0; real_gt], sufficient;
|miz}));;

let BOUND_THEOREM_SQRT = Miz3_inline.prove
 (`!beta Sigma omega B DSF H R Tp X g sigma v.
        (!i. i >= 0 ==> beta i > &0) /\
        &1 / &4 <= X /\ X < &1 /\
        (!x. &1 / &4 <= x /\ x < &1
             ==> g x = (&1 + sigma x) / sqrt x /\
                 abs(sigma x) <= Sigma) /\
        (!i. i >= 1 ==> (!x. abs (x - DSF i x) <= omega i)) /\
        B 0 = &1 /\ H 0 = &0 /\ R 0 = X / &2 /\
        (!i. Tp i = (if i = 0 then &2 else &1) * g(X) * R i) /\
        (!i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
        (!i. B (i + 1) = beta (i + 1) * B i) /\
        (!i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
        (!i. R (i + 1) =
             beta (i + 1) * R i -  v(i + 1) * (H(i + 1) + H i) / &2)
        ==> ?tau.
                  (!u. tau 0 u = u) /\
                  (!i u. tau (i + 1) u =
                         beta (i + 1) *
                         (if i = 0 then Sigma
                          else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i))
                          * tau i u +
                         omega (i + 1)) /\
                  (!i. abs(sqrt X - H i)
                       <= max (tau i (&1 / &2)) (tau i (&1)) / B i)`,
  ("@binding:Examples/digit_serial_methods.ml:491:4:BOUND_THEOREM_SQRT:0", {miz|forall beta Sigma omega B DSF H R Tp X g sigma v.
    (forall i. i >= 0 ==> beta i > &0) /\
    &1 / &4 <= X /\
    X < &1 /\
    (forall x.
         &1 / &4 <= x /\ x < &1
         ==> g x = (&1 + sigma x) / sqrt x /\ abs (sigma x) <= Sigma) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X / &2 /\
    (forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i.
         R (i + 1) =
         beta (i + 1) * R i - v (i + 1) * (H (i + 1) + H i) / &2)
    ==> (exists tau.
             (forall u. tau 0 u = u) /\
             (forall i u.
                  tau (i + 1) u =
                  beta (i + 1) *
                  (if i = 0
                   then Sigma
                   else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                  tau i u +
                  omega (i + 1)) /\
             (forall i.
                  abs (sqrt X - H i) <=
                  max (tau i (&1 / &2)) (tau i (&1)) / B i))
proof
  let beta be num->real;
  let Sigma be real;
  let omega B be num->real;
  let DSF be num->real->real;
  let H R Tp be num->real;
  let X be real;
  let g sigma be real->real;
  let v be num->real;
  (forall i. &0 < beta i) /\
  &1 / &4 <= X /\
  X < &1 /\
  (forall x.
       &1 / &4 <= x /\ x < &1
       ==> g x = (&1 + sigma x) / sqrt x /\ abs (sigma x) <= Sigma) /\
  (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
  B 0 = &1 /\
  H 0 = &0 /\
  R 0 = X / &2 /\
  (forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i) /\
  (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
  (forall i. B (i + 1) = beta (i + 1) * B i) /\
  (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
  (forall i.
       R (i + 1) =
       beta (i + 1) * R i - v (i + 1) * (H (i + 1) + H i) / &2)
  ==> (exists tau.
           (forall u. tau 0 u = u) /\
           (forall i u.
                tau (i + 1) u =
                beta (i + 1) *
                (if i = 0
                 then Sigma
                 else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                tau i u +
                omega (i + 1)) /\
           (forall i.
                abs (sqrt X - H i) <=
                max (tau i (&1 / &2)) (tau i (&1)) / B i)) [sufficient]
  proof
    assume (forall i. &0 < beta i) /\
    &1 / &4 <= X /\
    X < &1 /\
    (forall x.
         &1 / &4 <= x /\ x < &1
         ==> g x = (&1 + sigma x) / sqrt x /\ abs (sigma x) <= Sigma) /\
    (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X / &2 /\
    (forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
    (forall i. B (i + 1) = beta (i + 1) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i.
         R (i + 1) =
         beta (i + 1) * R i - v (i + 1) * (H (i + 1) + H i) / &2) [hyp];
    forall i. &0 < beta i [part] by MESON_TAC, hyp;
    &1 / &4 <= X [part2] by MESON_TAC, hyp;
    X < &1 [part3] by MESON_TAC, hyp;
    forall x.
        &1 / &4 <= x /\ x < &1
        ==> g x = (&1 + sigma x) / sqrt x /\ abs (sigma x) <= Sigma [part4] by MESON_TAC, hyp;
    forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i) [part5] by MESON_TAC, hyp;
    B 0 = &1 [part6] by MESON_TAC, hyp;
    H 0 = &0 [part7] by MESON_TAC, hyp;
    R 0 = X / &2 [part8] by MESON_TAC, hyp;
    forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i [part9] by MESON_TAC, hyp;
    forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i) [part10] by MESON_TAC, hyp;
    forall i. B (i + 1) = beta (i + 1) * B i [part11] by MESON_TAC, hyp;
    forall i. H (i + 1) = H i + v (i + 1) / B (i + 1) [part12] by MESON_TAC, hyp;
    forall i.
        R (i + 1) = beta (i + 1) * R i - v (i + 1) * (H (i + 1) + H i) / &2 [part13] by MESON_TAC, hyp;
    &0 <= Sigma [fact]
    proof
      &1 / &4 <= &1 / &2 /\ &1 / &2 < &1
      ==> g (&1 / &2) = (&1 + sigma (&1 / &2)) / sqrt (&1 / &2) /\
          abs (sigma (&1 / &2)) <= Sigma [fact7] by SPEC `&1 / &2`, part4;
      (&1 / &4 <= &1 / &2 /\ &1 / &2 < &1
       ==> g (&1 / &2) = (&1 + sigma (&1 / &2)) / sqrt (&1 / &2) /\
           abs (sigma (&1 / &2)) <= Sigma)
      ==> &0 <= Sigma [sufficient66] by REAL_ARITH_TAC, part, part2, part3, part5, part6, part7, part8, part9, part10, part11, part12, part13;
    qed by MATCH_MP_TAC, sufficient66, fact7;
    forall i. &0 < B i [fact2]
    proof
      &0 < B 0 [base2] by ASM_SIMP_TAC [REAL_LT_MUL; ADD1; REAL_LT_01], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact;
      now [step2]
        let i be num;
        assume &0 < B i [hyp12];
        thus &0 < B (SUC i) by ASM_SIMP_TAC [REAL_LT_MUL; ADD1; REAL_LT_01], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, hyp12;
      end;
    qed by INDUCT_TAC, base2, step2;
    &0 < X [fact3] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2;
    &0 < sqrt X [fact4] by ASM_MESON_TAC [SQRT_POS_LT], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3;
    now [sufficient2]
      let psi PSI be num->real#real->real;
      assume (\i (u,t).
           if i = 0 then Sigma else Sigma + (&1 + Sigma) * t / (&2 * u * B i)) =
      PSI [hyp2];
      assume (\i (u,t).
           if i = 0
           then sigma X
           else (&1 + sigma X) * (&1 - t / (&2 * u * B i)) - &1) =
      psi [hyp3];
      thus exists tau.
          (forall u. tau 0 u = u) /\
          (forall i u.
               tau (i + 1) u =
               beta (i + 1) *
               (if i = 0
                then Sigma
                else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
               tau i u +
               omega (i + 1)) /\
          (forall i.
               abs (sqrt X - H i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i)
      proof
        now [sufficient3]
          let tau be num->real->real;
          assume forall u. tau 0 u = u [hyp4];
          assume forall i u.
              tau (i + 1) u =
              beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) [hyp5];
          thus exists tau.
              (forall u. tau 0 u = u) /\
              (forall i u.
                   tau (i + 1) u =
                   beta (i + 1) *
                   (if i = 0
                    then Sigma
                    else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                   tau i u +
                   omega (i + 1)) /\
              (forall i.
                   abs (sqrt X - H i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i)
          proof
            now [sufficient4]
              let Tl be num->real;
              assume Tl 0 = sqrt X [hyp6];
              assume forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1) [hyp7];
              thus exists tau.
                  (forall u. tau 0 u = u) /\
                  (forall i u.
                       tau (i + 1) u =
                       beta (i + 1) *
                       (if i = 0
                        then Sigma
                        else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                       tau i u +
                       omega (i + 1)) /\
                  (forall i.
                       abs (sqrt X - H i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i)
              proof
                set taup = \i u. (&1 + PSI i (u,tau i u)) * tau i u [definition];
                (\i u. (&1 + PSI i (u,tau i u)) * tau i u) = taup [fold] by SYM, definition;
                &0 < sqrt X /\
                (forall i. &0 < beta i) /\
                (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                (forall i. abs (psi i (sqrt X,Tl i)) <= PSI i (sqrt X,abs (Tl i))) /\
                (forall i x y.
                     &0 <= x /\ x <= y ==> PSI i (sqrt X,x) <= PSI i (sqrt X,y)) /\
                (forall u. tau 0 u = u) /\
                (forall i u.
                     tau (i + 1) u =
                     beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                B 0 = &1 /\
                H 0 = &0 /\
                Tl 0 = sqrt X /\
                (forall i. Tp i = (&1 + psi i (sqrt X,Tl i)) * Tl i) /\
                (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                (forall i. B (i + 1) = beta (i + 1) * B i) /\
                (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v))) [first]
                proof
                  forall i. abs (psi i (sqrt X,Tl i)) <= PSI i (sqrt X,abs (Tl i)) [branch]
                  proof
                    let i be num;
                    abs
                    (if i = 0
                     then sigma X
                     else (&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i)) - &1) <=
                    (if i = 0
                     then Sigma
                     else Sigma + (&1 + Sigma) * abs (Tl i) / (&2 * sqrt X * B i)) [sufficient8]
                    proof
                      cases;
                      suppose i = 0 [case_hyp];
                      qed by ASM_SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp;
                      suppose ~(i = 0) [case_hyp2];
                        &0 < sqrt X /\ &0 < B i [sufficient19] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp2;
                        &0 < sqrt X * B i [sufficient18] by MATCH_MP_TAC REAL_LT_MUL, sufficient19;
                        abs (&2 * sqrt X * B i) = &2 * sqrt X * B i [sufficient17] by MATCH_MP_TAC (REAL_ARITH `&0 < x ==> abs(&2 * x) = &2 * x`), sufficient18;
                        abs (Tl i) / abs (&2 * sqrt X * B i) = abs (Tl i) / (&2 * sqrt X * B i) [sufficient16] by AP_TERM_TAC, sufficient17;
                        abs (Tl i) / abs (&2 * sqrt X * B i) <=
                        abs (Tl i) / (&2 * sqrt X * B i) [sufficient15] by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient16;
                        abs (Tl i / (&2 * sqrt X * B i)) <= abs (Tl i) / (&2 * sqrt X * B i) [sufficient14] by REWRITE_TAC [REAL_ABS_DIV], sufficient15;
                        abs (&1 + sigma X) <= &1 + Sigma /\
                        abs (Tl i / (&2 * sqrt X * B i)) <= abs (Tl i) / (&2 * sqrt X * B i) [sufficient13] by ASM_SIMP_TAC [REAL_ARITH `abs x <= a ==> abs(&1 + x) <= &1 + a`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp2, sufficient14;
                        &0 <= abs (&1 + sigma X) /\
                        abs (&1 + sigma X) <= &1 + Sigma /\
                        &0 <= abs (Tl i / (&2 * sqrt X * B i)) /\
                        abs (Tl i / (&2 * sqrt X * B i)) <= abs (Tl i) / (&2 * sqrt X * B i) [sufficient12] by REWRITE_TAC [REAL_ABS_POS], sufficient13;
                        abs (&1 + sigma X) * abs (Tl i / (&2 * sqrt X * B i)) <=
                        (&1 + Sigma) * abs (Tl i) / (&2 * sqrt X * B i) [sufficient11] by MATCH_MP_TAC REAL_LE_MUL2, sufficient12;
                        abs (sigma X) <= Sigma /\
                        abs ((&1 + sigma X) * Tl i / (&2 * sqrt X * B i)) <=
                        (&1 + Sigma) * abs (Tl i) / (&2 * sqrt X * B i) [sufficient10] by ASM_SIMP_TAC [REAL_ABS_MUL], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp2, sufficient11;
                        abs ((&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i)) - &1) <=
                        Sigma + (&1 + Sigma) * abs (Tl i) / (&2 * sqrt X * B i) [sufficient9] by MATCH_MP_TAC
                          (REAL_ARITH
                             `abs x <= a /\ abs((&1 + x) * y) <= b
                                ==> abs((&1 + x) * (&1 - y) - &1) <= a + b`), sufficient10;
                      qed by ASM_SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp2, sufficient9;
                    end;
                    abs
                    ((\(u,t).
                          if i = 0
                          then sigma X
                          else (&1 + sigma X) * (&1 - t / (&2 * u * B i)) - &1)
                    (sqrt X,Tl i)) <=
                    (\(u,t).
                         if i = 0 then Sigma else Sigma + (&1 + Sigma) * t / (&2 * u * B i))
                    (sqrt X,abs (Tl i)) [sufficient7] by REWRITE_TAC [], sufficient8;
                  qed by MAP_EVERY EXPAND_TAC ["PSI"; "psi"], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient7;
                  forall i x y.
                      &0 <= x /\ x <= y ==> PSI i (sqrt X,x) <= PSI i (sqrt X,y) [branch2]
                  proof
                    let i be num;
                    let x y be real;
                    assume &0 <= x /\ x <= y [hyp8];
                    &0 <= x [part14] by MESON_TAC, hyp8;
                    x <= y [part15] by MESON_TAC, hyp8;
                    (if i = 0
                     then Sigma
                     else Sigma + (&1 + Sigma) * x / (&2 * sqrt X * B i)) <=
                    (if i = 0
                     then Sigma
                     else Sigma + (&1 + Sigma) * y / (&2 * sqrt X * B i)) [sufficient21]
                    proof
                      cases;
                      suppose i = 0 [case_hyp3];
                      qed by ASM_REWRITE_TAC [REAL_LE_REFL; REAL_LE_LADD], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part14, part15, case_hyp3;
                      suppose ~(i = 0) [case_hyp4];
                        (&1 + Sigma) * x / (&2 * sqrt X * B i) <=
                        (&1 + Sigma) * y / (&2 * sqrt X * B i) [sufficient22] by ASM_SIMP_TAC
                          [REAL_LE_LADD;
                          REAL_LE_LMUL_EQ;
                          REAL_LE_DIV2_EQ;
                          REAL_ARITH `&0 <= s ==> &0 < &1 + s`;
                          REAL_LT_MUL;
                          REAL_ARITH `&0 < &2 * x <=> &0 < x`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part14, part15, case_hyp4;
                        Sigma + (&1 + Sigma) * x / (&2 * sqrt X * B i) <=
                        (if false
                         then Sigma
                         else Sigma + (&1 + Sigma) * y / (&2 * sqrt X * B i)) [reduced] by ASM_REWRITE_TAC [REAL_LE_REFL; REAL_LE_LADD], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part14, part15, case_hyp4, sufficient22;
                      qed by REWRITE_TAC, case_hyp4, reduced;
                    end;
                    (\(u,t).
                         if i = 0 then Sigma else Sigma + (&1 + Sigma) * t / (&2 * u * B i))
                    (sqrt X,x) <=
                    (\(u,t).
                         if i = 0 then Sigma else Sigma + (&1 + Sigma) * t / (&2 * u * B i))
                    (sqrt X,y) [sufficient20] by REWRITE_TAC [], sufficient21;
                  qed by EXPAND_TAC "PSI", part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part14, part15, sufficient20;
                  forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u [branch3] by (EXPAND_TAC "taup" THEN REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
                  forall i. Tp i = (&1 + psi i (sqrt X,Tl i)) * Tl i [branch4]
                  proof
                    let i be num;
                    (if i = 0 then &2 else &1) * g X * R i =
                    (&1 +
                     (if i = 0
                      then sigma X
                      else (&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i)) - &1)) *
                    Tl i [sufficient25]
                    proof
                      cases;
                      suppose i = 0 [case_hyp5];
                      qed by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC
                        [REAL_DIV_SQRT;
                        REAL_LT_IMP_LE;
                        REAL_ARITH `&2 * c / s * x / &2 = c * x / s`]), part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp5;
                      suppose ~(i = 0) [case_hyp6];
                        forall j. Tl j / B j = sqrt X - H j [fact5]
                        proof
                          Tl 0 / B 0 = sqrt X - H 0 [base] by ASM_REWRITE_TAC [REAL_SUB_RZERO; REAL_DIV_1; ADD1], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6;
                          now [step]
                            let j be num;
                            assume Tl j / B j = sqrt X - H j [hyp9];
                            thus Tl (SUC j) / B (SUC j) = sqrt X - H (SUC j)
                            proof
                              &0 < beta (j + 1) /\ &0 < B j [first3] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6;
                              &0 < beta (j + 1) /\ &0 < B j
                              ==> Tl j / B j = sqrt X - H j
                              ==> (beta (j + 1) * Tl j - DSF (j + 1) (beta (j + 1) * Tp j)) /
                                  (beta (j + 1) * B j) =
                                  sqrt X -
                                  (H j + DSF (j + 1) (beta (j + 1) * Tp j) / (beta (j + 1) * B j)) [second2] by CONV_TAC REAL_FIELD, part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6;
                              Tl j / B j = sqrt X - H j
                              ==> (beta (j + 1) * Tl j - DSF (j + 1) (beta (j + 1) * Tp j)) /
                                  (beta (j + 1) * B j) =
                                  sqrt X -
                                  (H j + DSF (j + 1) (beta (j + 1) * Tp j) / (beta (j + 1) * B j)) [sufficient46] by SUBGOAL_THEN `&0 < beta(j + 1) /\ &0 < B j` MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, first3, second2;
                              (beta (j + 1) * Tl j - DSF (j + 1) (beta (j + 1) * Tp j)) /
                              (beta (j + 1) * B j) =
                              sqrt X -
                              (H j + DSF (j + 1) (beta (j + 1) * Tp j) / (beta (j + 1) * B j)) [sufficient45] by MATCH_MP_TAC, sufficient46, hyp9;
                            qed by ASM_REWRITE_TAC [REAL_SUB_RZERO; REAL_DIV_1; ADD1], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, hyp9, sufficient45;
                          end;
                        qed by INDUCT_TAC, base, step;
                        exists b. &0 < b /\ R i / b = (sqrt X + H i) / &2 * Tl i / b [sufficient34]
                        proof
                          take B i;
                          R 0 = (X - H 0 pow 2) / &2 * B 0 /\
                          (forall j.
                               R j = (X - H j pow 2) / &2 * B j
                               ==> R (SUC j) = (X - H (SUC j) pow 2) / &2 * B (SUC j)) [sufficient39]
                          proof
                            thus R 0 = (X - H 0 pow 2) / &2 * B 0 by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5;
                            thus forall j.
                                R j = (X - H j pow 2) / &2 * B j
                                ==> R (SUC j) = (X - H (SUC j) pow 2) / &2 * B (SUC j)
                            proof
                              forall j.
                                  R j = (X - H j pow 2) / &2 * B j
                                  ==> beta (j + 1) * R j - v (j + 1) * (H (j + 1) + H j) / &2 =
                                      (X - H (j + 1) pow 2) / &2 * B (j + 1) [sufficient41]
                              proof
                                let j be num;
                                &0 < beta (j + 1) /\ &0 < B j [first2] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5;
                                &0 < beta (j + 1) /\ &0 < B j
                                ==> R j = (X - H j pow 2) / &2 * B j
                                ==> beta (j + 1) * (X - H j pow 2) / &2 * B j -
                                    v (j + 1) * ((H j + v (j + 1) / (beta (j + 1) * B j)) + H j) / &2 =
                                    (X - (H j + v (j + 1) / (beta (j + 1) * B j)) pow 2) / &2 *
                                    beta (j + 1) *
                                    B j [second] by CONV_TAC REAL_FIELD, part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5;
                                R j = (X - H j pow 2) / &2 * B j
                                ==> beta (j + 1) * (X - H j pow 2) / &2 * B j -
                                    v (j + 1) * ((H j + v (j + 1) / (beta (j + 1) * B j)) + H j) / &2 =
                                    (X - (H j + v (j + 1) / (beta (j + 1) * B j)) pow 2) / &2 *
                                    beta (j + 1) *
                                    B j [sufficient44] by SUBGOAL_THEN `&0 < beta(j + 1) /\ &0 < B j` MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, first2, second;
                                R j = (X - H j pow 2) / &2 * B j
                                ==> beta (j + 1) * (X - H j pow 2) / &2 * B j -
                                    v (j + 1) * ((H j + v (j + 1) / B (j + 1)) + H j) / &2 =
                                    (X - (H j + v (j + 1) / B (j + 1)) pow 2) / &2 * B (j + 1) [sufficient43] by REWRITE_TAC [ASSUME `!i. B (i + 1):real = beta (i + 1) * B i`], sufficient44;
                                R j = (X - H j pow 2) / &2 * B j
                                ==> beta (j + 1) * (X - H j pow 2) / &2 * B j -
                                    v (j + 1) * (H (j + 1) + H j) / &2 =
                                    (X - H (j + 1) pow 2) / &2 * B (j + 1) [sufficient42] by REWRITE_TAC
                                  [ASSUME `!i. H (i + 1):real = H i + v (i + 1) / B (i + 1)`], sufficient43;
                              qed by SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient42;
                              forall j.
                                  R j = (X - H j pow 2) / &2 * B j
                                  ==> R (j + 1) = (X - H (j + 1) pow 2) / &2 * B (j + 1) [sufficient40] by ONCE_REWRITE_TAC
                                [ASSUME
                                   `!i. R (i + 1) =
                                         beta (i + 1) * R i - v (i + 1) * (H (i + 1) + H i) / &2`], sufficient41;
                            qed by REWRITE_TAC [ADD1], sufficient40;
                          end;
                          forall j. R j = (X - H j pow 2) / &2 * B j [sufficient38] by MATCH_MP_TAC num_INDUCTION, sufficient39;
                          R i = (X - H i pow 2) / &2 * B i [sufficient37] by SPEC_TAC (`i:num`, `j:num`), part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient38;
                          R i / B i = (X - H i pow 2) / &2 [sufficient36] by ASM_SIMP_TAC [REAL_EQ_LDIV_EQ], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient37;
                          R i / B i = (sqrt X pow 2 - H i pow 2) / &2 [sufficient35] by ASM_SIMP_TAC [SQRT_POW_2; REAL_LT_IMP_LE], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient36;
                        qed by ASM_REWRITE_TAC
                          [REAL_ARITH
                             `(x + h) / &2 * (x - h) = (x pow 2 - h pow 2) / &2`], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient35;
                        R i = (sqrt X + H i) / &2 * Tl i [sufficient33] by MATCH_MP_TAC
                          (REAL_FIELD
                             `!b. &0 < b /\ x / b = y / &2 * z / b ==> x = y / &2 * z`), sufficient34;
                        R i = (sqrt X - Tl i / B i / &2) * Tl i [sufficient32] by ASM_REWRITE_TAC [REAL_ARITH `s - (s - h) / &2 = (s + h) / &2`], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, fact5, sufficient33;
                        &0 < B i /\ &0 < sqrt X /\ R i = (sqrt X - Tl i / B i / &2) * Tl i [sufficient31] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, sufficient32;
                        inv (sqrt X) * R i = (&1 - Tl i * inv (&2 * sqrt X * B i)) * Tl i [sufficient30] by MATCH_MP_TAC
                          (REAL_FIELD
                             `&0 < b /\ &0 < s /\ r = (s - t / b / &2) * t
                                ==> inv s * r = (&1 - t * inv(&2 * s * b)) * t`), sufficient31;
                        (&1 + sigma X) * inv (sqrt X) * R i =
                        (&1 + sigma X) * (&1 - Tl i * inv (&2 * sqrt X * B i)) * Tl i [sufficient29] by AP_TERM_TAC, sufficient30;
                        (&1 + sigma X) / sqrt X * R i =
                        ((&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i))) * Tl i [sufficient28] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient29;
                        g X * R i = ((&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i))) * Tl i [sufficient27] by ASM_SIMP_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, sufficient28;
                        &1 * g X * R i =
                        (&1 + (&1 + sigma X) * (&1 - Tl i / (&2 * sqrt X * B i)) - &1) * Tl i [sufficient26] by REWRITE_TAC [REAL_MUL_LID; REAL_ARITH `&1 + x - &1 = x`], sufficient27;
                      qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, case_hyp6, sufficient26;
                    end;
                    (if i = 0 then &2 else &1) * g X * R i =
                    (&1 +
                     (\(u,t).
                          if i = 0
                          then sigma X
                          else (&1 + sigma X) * (&1 - t / (&2 * u * B i)) - &1)
                     (sqrt X,Tl i)) *
                    Tl i [sufficient24] by REWRITE_TAC [], sufficient25;
                    (if i = 0 then &2 else &1) * g X * R i =
                    (&1 + psi i (sqrt X,Tl i)) * Tl i [sufficient23] by EXPAND_TAC "psi", part, part2, part3, part4, part5, part6, part7, part8, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient24;
                  qed by FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th]), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient23;
                  forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)) [branch5]
                  proof
                    let i be num;
                    let p be real->real;
                    assume posynomial p [hyp10];
                    posynomial
                    (\v.
                         if i = 0
                         then Sigma
                         else Sigma + (&1 + Sigma) * p v / (&2 * v * B i)) [sufficient48]
                    proof
                      cases;
                      suppose i = 0 [case_hyp7];
                      qed by ASM_SIMP_TAC [POSYNOMIAL_CONST], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, case_hyp7;
                      suppose ~(i = 0) [case_hyp8];
                        posynomial (\v. p v / v) [sufficient57] by MATCH_MP_TAC POSYNOMIAL_VDIV, hyp10;
                        posynomial (\v. p v / v) /\ &0 < inv (&2) * inv (B i) [sufficient56] by ASM_SIMP_TAC
                          [REAL_LT_INV_EQ; REAL_ARITH `&0 < inv(&2) * x <=> &0 < x`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, case_hyp8, sufficient57;
                        posynomial (\v. (inv (&2) * inv (B i)) * p v / v) [sufficient55] by MATCH_MP_TAC POSYNOMIAL_CMUL, sufficient56;
                        posynomial (\v. p v * inv (&2) * inv v * inv (B i)) [sufficient54] by REWRITE_TAC
                          [REAL_ARITH `x * inv(&2) * inv y * z = (inv(&2) * z) * x / y`], sufficient55;
                        posynomial (\v. p v / (&2 * v * B i)) [sufficient53] by REWRITE_TAC [real_div; REAL_INV_MUL], sufficient54;
                        posynomial (\v. &1 + Sigma) /\ posynomial (\v. p v / (&2 * v * B i)) [sufficient52] by ASM_SIMP_TAC
                          [POSYNOMIAL_CONST; REAL_ARITH `&0 <= s ==> &0 <= &1 + s`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, case_hyp8, sufficient53;
                        posynomial (\v. (&1 + Sigma) * p v / (&2 * v * B i)) [sufficient51] by MATCH_MP_TAC POSYNOMIAL_MUL, sufficient52;
                        posynomial (\v. Sigma) /\
                        posynomial (\v. (&1 + Sigma) * p v / (&2 * v * B i)) [sufficient50] by ASM_SIMP_TAC [POSYNOMIAL_CONST], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, case_hyp8, sufficient51;
                        posynomial (\v. Sigma + (&1 + Sigma) * p v / (&2 * v * B i)) [sufficient49] by MATCH_MP_TAC POSYNOMIAL_ADD, sufficient50;
                      qed by ASM_SIMP_TAC [POSYNOMIAL_CONST], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, case_hyp8, sufficient49;
                    end;
                    posynomial
                    (\v.
                         (\(u,t).
                              if i = 0
                              then Sigma
                              else Sigma + (&1 + Sigma) * t / (&2 * u * B i))
                         (v,p v)) [sufficient47] by REWRITE_TAC [], sufficient48;
                  qed by EXPAND_TAC "PSI", part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, hyp10, sufficient47;
                qed by REPEAT CONJ_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, fact4, part, part5, branch, branch2, hyp4, hyp5, branch3, part6, part7, hyp6, branch4, part10, part11, part12, hyp7, branch5;
                (forall i. sqrt X = H i + Tl i / B i) /\
                (forall i. abs (Tl i) <= tau i (sqrt X)) /\
                (forall i. abs (Tp i) <= taup i (sqrt X)) /\
                (forall a b.
                     real_interval [a,b] SUBSET {x | &0 < x}
                     ==> (forall i u.
                              u IN real_interval [a,b]
                              ==> tau i u <= max (tau i a) (tau i b) /\
                                  taup i u <= max (taup i a) (taup i b)))
                ==> (exists tau.
                         (forall u. tau 0 u = u) /\
                         (forall i u.
                              tau (i + 1) u =
                              beta (i + 1) *
                              (if i = 0
                               then Sigma
                               else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                              tau i u +
                              omega (i + 1)) /\
                         (forall i.
                              abs (sqrt X - H i) <=
                              max (tau i (&1 / &2)) (tau i (&1)) / B i)) [second3]
                proof
                  assume (forall i. sqrt X = H i + Tl i / B i) /\
                  (forall i. abs (Tl i) <= tau i (sqrt X)) /\
                  (forall i. abs (Tp i) <= taup i (sqrt X)) /\
                  (forall a b.
                       real_interval [a,b] SUBSET {x | &0 < x}
                       ==> (forall i u.
                                u IN real_interval [a,b]
                                ==> tau i u <= max (tau i a) (tau i b) /\
                                    taup i u <= max (taup i a) (taup i b))) [hyp11];
                  forall i. sqrt X = H i + Tl i / B i [part16] by MESON_TAC, hyp11;
                  forall i. abs (Tl i) <= tau i (sqrt X) [part17] by MESON_TAC, hyp11;
                  forall i. abs (Tp i) <= taup i (sqrt X) [part18] by MESON_TAC, hyp11;
                  forall a b.
                      real_interval [a,b] SUBSET {x | &0 < x}
                      ==> (forall i u.
                               u IN real_interval [a,b]
                               ==> tau i u <= max (tau i a) (tau i b) /\
                                   taup i u <= max (taup i a) (taup i b)) [part19] by MESON_TAC, hyp11;
                  (forall i u.
                       beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) =
                       beta (i + 1) *
                       (if i = 0
                        then Sigma
                        else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                       tau i u +
                       omega (i + 1)) /\
                  (forall i.
                       abs (Tl i / B i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i) [sufficient59]
                  proof
                    thus forall i u.
                        beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1) =
                        beta (i + 1) *
                        (if i = 0
                         then Sigma
                         else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                        tau i u +
                        omega (i + 1) by (EXPAND_TAC "PSI" THEN REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, part19;
                    thus forall i. abs (Tl i / B i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i
                    proof
                      forall i. abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [sufficient60]
                      proof
                        let i be num;
                        real_interval [&1 / &2,&1] SUBSET {x | &0 < x}
                        ==> (forall i u.
                                 u IN real_interval [&1 / &2,&1]
                                 ==> tau i u <= max (tau i (&1 / &2)) (tau i (&1)) /\
                                     taup i u <= max (taup i (&1 / &2)) (taup i (&1))) [fact6] by SPECL [`&1 / &2`; `&1`], part19;
                        forall x. &1 / &2 <= x /\ x <= &1 ==> &0 < x [first4] by REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18;
                        (forall i u.
                             &1 / &2 <= u /\ u <= &1
                             ==> tau i u <= max (tau i (&1 / &2)) (tau i (&1)) /\
                                 taup i u <= max (taup i (&1 / &2)) (taup i (&1)))
                        ==> abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [second4]
                        proof
                          &1 / &2 <= sqrt X /\ sqrt X <= &1 [first5]
                          proof
                            thus &1 / &2 <= sqrt X
                            proof
                              (&1 / &2) pow 2 <= X [sufficient65] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18;
                            qed by MATCH_MP_TAC REAL_LE_RSQRT, sufficient65;
                            thus sqrt X <= &1
                            proof
                              &0 <= &1 /\ X <= &1 pow 2 [sufficient64] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18;
                            qed by MATCH_MP_TAC REAL_LE_LSQRT, sufficient64;
                          end;
                          tau i (sqrt X) <= max (tau i (&1 / &2)) (tau i (&1)) /\
                          taup i (sqrt X) <= max (taup i (&1 / &2)) (taup i (&1))
                          ==> abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [second5] by ASM_MESON_TAC [REAL_LE_TRANS], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18;
                          (&1 / &2 <= sqrt X /\ sqrt X <= &1
                           ==> tau i (sqrt X) <= max (tau i (&1 / &2)) (tau i (&1)) /\
                               taup i (sqrt X) <= max (taup i (&1 / &2)) (taup i (&1)))
                          ==> abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [sufficient63] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, first5, second5;
                        qed by DISCH_THEN ((o) MP_TAC (SPECL [`i:num`; `sqrt X`])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, sufficient63;
                        ((forall x. &1 / &2 <= x /\ x <= &1 ==> &0 < x)
                         ==> (forall i u.
                                  &1 / &2 <= u /\ u <= &1
                                  ==> tau i u <= max (tau i (&1 / &2)) (tau i (&1)) /\
                                      taup i u <= max (taup i (&1 / &2)) (taup i (&1))))
                        ==> abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [sufficient62] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, first4, second4;
                        (real_interval [&1 / &2,&1] SUBSET {x | &0 < x}
                         ==> (forall i u.
                                  u IN real_interval [&1 / &2,&1]
                                  ==> tau i u <= max (tau i (&1 / &2)) (tau i (&1)) /\
                                      taup i u <= max (taup i (&1 / &2)) (taup i (&1))))
                        ==> abs (Tl i) <= max (tau i (&1 / &2)) (tau i (&1)) [sufficient61] by REWRITE_TAC [SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM], sufficient62;
                      qed by MATCH_MP_TAC, sufficient61, fact6;
                    qed by ASM_SIMP_TAC
                      [REAL_ABS_DIV;
                      REAL_LE_DIV2_EQ;
                      REAL_ARITH `&0 < b ==> abs b = b`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, part19, sufficient60;
                  end;
                  (forall u. tau 0 u = u) /\
                  (forall i u.
                       tau (i + 1) u =
                       beta (i + 1) *
                       (if i = 0
                        then Sigma
                        else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                       tau i u +
                       omega (i + 1)) /\
                  (forall i.
                       abs (sqrt X - H i) <= max (tau i (&1 / &2)) (tau i (&1)) / B i) [sufficient58] by ASM_REWRITE_TAC [REAL_ADD_SUB], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, part19, sufficient59;
                qed by EXISTS_TAC `tau:num->real->real`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, part16, part17, part18, part19, sufficient58;
                (&0 < sqrt X /\
                 (forall i. &0 < beta i) /\
                 (forall i. 1 <= i ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                 (forall i. abs (psi i (sqrt X,Tl i)) <= PSI i (sqrt X,abs (Tl i))) /\
                 (forall i x y.
                      &0 <= x /\ x <= y ==> PSI i (sqrt X,x) <= PSI i (sqrt X,y)) /\
                 (forall u. tau 0 u = u) /\
                 (forall i u.
                      tau (i + 1) u =
                      beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                 (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                 B 0 = &1 /\
                 H 0 = &0 /\
                 Tl 0 = sqrt X /\
                 (forall i. Tp i = (&1 + psi i (sqrt X,Tl i)) * Tl i) /\
                 (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                 (forall i. B (i + 1) = beta (i + 1) * B i) /\
                 (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                 (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                 (forall i p. posynomial p ==> posynomial (\v. PSI i (v,p v)))
                 ==> (forall i. sqrt X = H i + Tl i / B i) /\
                     (forall i. abs (Tl i) <= tau i (sqrt X)) /\
                     (forall i. abs (Tp i) <= taup i (sqrt X)) /\
                     (forall a b.
                          real_interval [a,b] SUBSET {x | &0 < x}
                          ==> (forall i u.
                                   u IN real_interval [a,b]
                                   ==> tau i u <= max (tau i a) (tau i b) /\
                                       taup i u <= max (taup i a) (taup i b))))
                ==> (exists tau.
                         (forall u. tau 0 u = u) /\
                         (forall i u.
                              tau (i + 1) u =
                              beta (i + 1) *
                              (if i = 0
                               then Sigma
                               else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                              tau i u +
                              omega (i + 1)) /\
                         (forall i.
                              abs (sqrt X - H i) <=
                              max (tau i (&1 / &2)) (tau i (&1)) / B i)) [sufficient6] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, first, second3;
                (&0 < sqrt X /\
                 (forall i. i >= 0 ==> beta i > &0) /\
                 (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= omega i)) /\
                 (forall i.
                      i >= 0 ==> abs (psi i (sqrt X,Tl i)) <= PSI i (sqrt X,abs (Tl i))) /\
                 (forall i x y.
                      &0 <= x /\ x <= y ==> PSI i (sqrt X,x) <= PSI i (sqrt X,y)) /\
                 (forall u. tau 0 u = u) /\
                 (forall i u.
                      tau (i + 1) u =
                      beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1)) /\
                 (forall i u. taup i u = (&1 + PSI i (u,tau i u)) * tau i u) /\
                 B 0 = &1 /\
                 H 0 = &0 /\
                 Tl 0 = sqrt X /\
                 (forall i. Tp i = (&1 + psi i (sqrt X,Tl i)) * Tl i) /\
                 (forall i. v (i + 1) = DSF (i + 1) (beta (i + 1) * Tp i)) /\
                 (forall i. B (i + 1) = beta (i + 1) * B i) /\
                 (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
                 (forall i. Tl (i + 1) = beta (i + 1) * Tl i - v (i + 1)) /\
                 (forall i p.
                      i >= 0 /\ posynomial p ==> posynomial (\v. PSI i (v,p v)))
                 ==> (forall i. sqrt X = H i + Tl i / B i) /\
                     (forall i. abs (Tl i) <= tau i (sqrt X)) /\
                     (forall i. abs (Tp i) <= taup i (sqrt X)) /\
                     (forall a b.
                          real_interval [a,b] SUBSET {x | x > &0}
                          ==> (forall i u.
                                   u IN real_interval [a,b]
                                   ==> tau i u <= max (tau i a) (tau i b) /\
                                       taup i u <= max (taup i a) (taup i b))))
                ==> (exists tau.
                         (forall u. tau 0 u = u) /\
                         (forall i u.
                              tau (i + 1) u =
                              beta (i + 1) *
                              (if i = 0
                               then Sigma
                               else Sigma + (&1 + Sigma) * tau i u / (&2 * u * B i)) *
                              tau i u +
                              omega (i + 1)) /\
                         (forall i.
                              abs (sqrt X - H i) <=
                              max (tau i (&1 / &2)) (tau i (&1)) / B i)) [sufficient5] by REWRITE_TAC [GE; LE_0; real_gt], sufficient6;
              qed by MP_TAC
                (ISPECL
                   [`sqrt X`;
                   `beta:num->real`;
                   `omega:num->real`;
                   `DSF:num->real->real`;
                   `B:num->real`;
                   `H:num->real`;
                   `v:num->real`;
                   `Tl:num->real`;
                   `Tp:num->real`;
                   `PSI:num->real#real->real`;
                   `psi:num->real#real->real`;
                   `tau:num->real->real`;
                   `taup:num->real->real`] FULL_COROLLARY), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient5;
            end;
          qed by (o)
            (X_CHOOSE_THEN `Tl:num->real`
               ((o) STRIP_ASSUME_TAC (REWRITE_RULE [ADD1])))
            (prove_recursive_functions_exist num_RECURSION)
            `Tl 0 = sqrt(X) /\
              !i. Tl (SUC i) = beta (i + 1) * Tl i - v (i + 1)`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, hyp4, hyp5, sufficient4;
        end;
      qed by (o)
        (X_CHOOSE_THEN `tau:num->real->real`
           ((o) STRIP_ASSUME_TAC (REWRITE_RULE [ADD1])))
        (prove_recursive_functions_exist num_RECURSION)
        `(!u:real. tau 0 u = u) /\
           (!i u. tau (SUC i) u =
                  beta (i + 1) * PSI i (u,tau i u) * tau i u + omega (i + 1))`, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, hyp2, hyp3, sufficient3;
    end;
  qed by MAP_EVERY ABBREV_TAC
    [`PSI:num->real#real->real = \i (u,t).
          if i = 0 then Sigma
          else Sigma + (&1 + Sigma) * t / (&2 * u * B i)`;
    `psi:num->real#real->real = \i (u,t).
          if i = 0 then sigma(X)
          else (&1 + sigma(X:real)) * (&1 - t / (&2 * u * B i)) - &1`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, fact, fact2, fact3, fact4, sufficient2;
qed by REWRITE_TAC [GE; LE_0; real_gt], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Automatically instantiate the theorems and derive error bounds.           *)
(*                                                                           *)
(* th = theorem to instantiate (BOUND_THEOREM_DIV or BOUND_THEOREM_SQRT)     *)
(* beta, sigma, omega = HOL term instantiations for corresponding parameters *)
(* n = number of iterations: result will provide bounds for H_0, ..., H_n    *)
(* d = number of fraction digits in resulting digit bounds                   *)
(* ------------------------------------------------------------------------- *)

let BOUNDS_INSTATIATION =
  let pth = Miz3_inline.prove
     (`x <= a / b ==> &0 <= b ==> !a'. a <= a' ==> x <= a' / b`,
      ("@binding:Examples/digit_serial_methods.ml:672:12:__miz3_local_30789:0", {miz|parameter a x b be real;
x <= a / b ==> &0 <= b ==> (forall a'. a <= a' ==> x <= a' / b)
proof
  assume x <= a / b [hyp];
  assume &0 <= b [hyp2];
  let a' be real;
  assume a <= a' [hyp3];
  a <= a' /\ &0 <= inv b [sufficient4] by ASM_REWRITE_TAC [REAL_LE_INV_EQ], hyp2, hyp3;
  a * inv b <= a' * inv b [sufficient3] by MATCH_MP_TAC REAL_LE_RMUL, sufficient4;
  a / b <= a' / b [sufficient2] by REWRITE_TAC [real_div], sufficient3;
  x <= a / b /\ a / b <= a' / b [sufficient] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient2;
qed by TRANS_TAC REAL_LE_TRANS `a / b:real`, hyp, hyp2, hyp3, sufficient;
|miz})) in
  let rec calc rews (thb,ths) n =
    if n = 0 then [thb] else
    let oths = calc rews (thb,ths) (n - 1) in
    let th1 = CONV_RULE NUM_REDUCE_CONV (SPEC(mk_small_numeral(n - 1)) ths) in
    let th2 = GEN_REWRITE_RULE TOP_DEPTH_CONV (hd oths::rews) th1 in
    let th3 = CONV_RULE REAL_RAT_REDUCE_CONV th2 in
    th3::oths in
  fun th beta sigma omega n d ->
    let ith = BETA_RULE (SPECL [beta; sigma; omega] th) in
    let avs,itm = strip_forall(concl ith) in
    let hth = ASSUME (rand(lhand itm)) in
    let eth = MP (SPECL avs ith) (CONJ (REAL_ARITH(lhand(lhand itm))) hth) in
    let ev,ebod = dest_exists(concl eth) in
    let [th0;th1;bth] = CONJUNCTS(ASSUME ebod) in
    let (th_b,th_s) =
      let hths = CONJUNCTS hth in
      el (if th = BOUND_THEOREM_DIV then 6 else 4) hths,
      el (if th = BOUND_THEOREM_DIV then 11 else 9) hths in
    let bths = calc [] (th_b,th_s) n in
    let tths_lo =
      calc bths (SPEC (if th = BOUND_THEOREM_DIV then `&1 / &4` else `&1 / &2`)
                 th0,
            SPEC (if th = BOUND_THEOREM_DIV then `&1 / &4` else `&1 / &2`)
                 (GEN_REWRITE_RULE I [SWAP_FORALL_THM] th1)) n
    and tths_hi =
      calc bths (SPEC `&1:real` th0,
            SPEC `&1:real` (GEN_REWRITE_RULE I [SWAP_FORALL_THM] th1)) n in
    let aths = map
     (CONV_RULE REAL_RAT_REDUCE_CONV o
      REWRITE_RULE(tths_lo@tths_hi) o
      C SPEC bth o mk_small_numeral) (0--n) in
    let weaken th =
      let th1 = MATCH_MP pth th in
      let th2 = GEN_REWRITE_CONV RAND_CONV bths (lhand(concl th1)) in
      let th3 = CONV_RULE(RAND_CONV REAL_RAT_REDUCE_CONV) th2 in
      let th4 = MP th1 (EQT_ELIM th3) in
      let rr = rat_of_term(lhand(lhand(snd(dest_forall(concl th4))))) in
      let yy = pow10 d in
      let xx = ceiling_num(yy */ rr) in
      let th5 = SPECL [mk_numeral xx; mk_numeral yy] DECIMAL in
      let th6 = SPEC (lhand(concl th5)) th4 in
      MP th6 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th6)))) in
    let ath = end_itlist CONJ (map weaken aths) in
    GENL avs (DISCH_ALL (CHOOSE(ev,eth) ath));;

(* ------------------------------------------------------------------------- *)
(* A slightly larger / more complicated example as a stress-test.            *)
(* ------------------------------------------------------------------------- *)

BOUNDS_INSTATIATION BOUND_THEOREM_SQRT
 `(\i. if i = 2 then &32 else if i = 5 then &64 else &128):num->real`
 `inv(&2 pow 8):real`
 `(\i. if i = 0 then &1 / &2 else &9 / &16):num->real`
 7 6;;

(* ------------------------------------------------------------------------- *)
(* The actual examples in the table.                                         *)
(* ------------------------------------------------------------------------- *)

let TABLE_PART_1 = (Miz3_inline.theorem "@binding:Examples/digit_serial_methods.ml:736:4:TABLE_PART_1:0" {miz|forall B DSF H R Tp X Y g sigma v.
    &1 / &2 <= X /\
    X < &1 /\
    &1 <= Y /\
    Y < &2 /\
    (forall y.
         &1 <= y /\ y < &2
         ==> g y = (&1 + sigma y) / y /\
             abs (sigma y) <= inv (&2 pow 9)) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= &5 / &8)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X /\
    (forall i. Tp i = g Y * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (&128 * Tp i)) /\
    (forall i. B (i + 1) = &128 * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i. R (i + 1) = &128 * R i - v (i + 1) * Y)
    ==> abs (X / Y - H 0) <= #1.0000 / B 0 /\
        abs (X / Y - H 1) <= #0.8750 / B 1 /\
        abs (X / Y - H 2) <= #0.8438 / B 2 /\
        abs (X / Y - H 3) <= #0.8360 / B 3 /\
        abs (X / Y - H 4) <= #0.8340 / B 4 by BOUNDS_INSTATIATION BOUND_THEOREM_DIV `(\i. &128):num->real`
  `inv(&2 pow 9):real` `(\i. &5 / &8):num->real` 4
  4;
|miz});;

let TABLE_PART_2 = (Miz3_inline.theorem "@binding:Examples/digit_serial_methods.ml:742:4:TABLE_PART_2:0" {miz|!B DSF H R Tp X Y g sigma v. (&1 / &2 <= X /\
X < &1 /\
&1 <= Y /\
Y < &2 /\
(forall y.
     &1 <= y /\ y < &2
     ==> g y = (&1 + sigma y) / y /\ abs (sigma y) <= inv (&2 pow 9)) /\
(forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= &5 / &8)) /\
B 0 = &1 /\
H 0 = &0 /\
R 0 = X /\
(forall i. Tp i = g Y * R i) /\
(forall i.
     v (i + 1) = DSF (i + 1) ((if i + 1 = 2 then &32 else &128) * Tp i)) /\
(forall i. B (i + 1) = (if i + 1 = 2 then &32 else &128) * B i) /\
(forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
(forall i.
     R (i + 1) =
     (if i + 1 = 2 then &32 else &128) * R i - v (i + 1) * Y)
==> abs (X / Y - H 0) <= #1.0000 / B 0 /\
    abs (X / Y - H 1) <= #0.8750 / B 1 /\
    abs (X / Y - H 2) <= #0.6797 / B 2 /\
    abs (X / Y - H 3) <= #0.7950 / B 3 /\
    abs (X / Y - H 4) <= #0.8238 / B 4) by BOUNDS_INSTATIATION BOUND_THEOREM_DIV
  `(\i. if i = 2 then &32 else &128):num->real`
  `inv(&2 pow 9):real` `(\i. &5 / &8):num->real` 4
  4;
|miz});;

let TABLE_PART_3 = (Miz3_inline.theorem "@binding:Examples/digit_serial_methods.ml:748:4:TABLE_PART_3:0" {miz|forall B DSF H R Tp X g sigma v.
    &1 / &4 <= X /\
    X < &1 /\
    (forall x.
         &1 / &4 <= x /\ x < &1
         ==> g x = (&1 + sigma x) / sqrt x /\
             abs (sigma x) <= inv (&2 pow 9)) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= &5 / &8)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X / &2 /\
    (forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i) /\
    (forall i. v (i + 1) = DSF (i + 1) (&128 * Tp i)) /\
    (forall i. B (i + 1) = &128 * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i.
         R (i + 1) = &128 * R i - v (i + 1) * (H (i + 1) + H i) / &2)
    ==> abs (sqrt X - H 0) <= #1.0000 / B 0 /\
        abs (sqrt X - H 1) <= #0.8750 / B 1 /\
        abs (sqrt X - H 2) <= #1.3761 / B 2 /\
        abs (sqrt X - H 3) <= #0.9839 / B 3 /\
        abs (sqrt X - H 4) <= #0.8711 / B 4 by BOUNDS_INSTATIATION BOUND_THEOREM_SQRT `(\i. &128):num->real`
  `inv(&2 pow 9):real` `(\i. &5 / &8):num->real` 4
  4;
|miz});;

let TABLE_PART_4 = (Miz3_inline.theorem "@binding:Examples/digit_serial_methods.ml:754:4:TABLE_PART_4:0" {miz|forall B DSF H R Tp X g sigma v.
    &1 / &4 <= X /\
    X < &1 /\
    (forall x.
         &1 / &4 <= x /\ x < &1
         ==> g x = (&1 + sigma x) / sqrt x /\
             abs (sigma x) <= inv (&2 pow 9)) /\
    (forall i. i >= 1 ==> (forall x. abs (x - DSF i x) <= &5 / &8)) /\
    B 0 = &1 /\
    H 0 = &0 /\
    R 0 = X / &2 /\
    (forall i. Tp i = (if i = 0 then &2 else &1) * g X * R i) /\
    (forall i.
         v (i + 1) =
         DSF (i + 1) ((if i + 1 = 2 then &32 else &128) * Tp i)) /\
    (forall i. B (i + 1) = (if i + 1 = 2 then &32 else &128) * B i) /\
    (forall i. H (i + 1) = H i + v (i + 1) / B (i + 1)) /\
    (forall i.
         R (i + 1) =
         (if i + 1 = 2 then &32 else &128) * R i -
         v (i + 1) * (H (i + 1) + H i) / &2)
    ==> abs (sqrt X - H 0) <= #1.0000 / B 0 /\
        abs (sqrt X - H 1) <= #0.8750 / B 1 /\
        abs (sqrt X - H 2) <= #0.8128 / B 2 /\
        abs (sqrt X - H 3) <= #0.8489 / B 3 /\
        abs (sqrt X - H 4) <= #0.8374 / B 4 by BOUNDS_INSTATIATION BOUND_THEOREM_SQRT
  `(\i. if i = 2 then &32 else &128):num->real`
  `inv(&2 pow 9):real` `(\i. &5 / &8):num->real` 4
  4;
|miz});;
