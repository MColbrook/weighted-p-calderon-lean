module
public import FiniteBilinearProductJetHolder
public import FiniteCompactConvexJetHolderBudgets
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Actual finite Holder calculus for the literal classical commutator.
Only actual top jets are input. Compact convex lower-jet caps and Holder
bounds are DERIVED before the actual product rule. The full differentiated
load Df - sum Da*G is therefore C^r with SAME-exponent top-jet Holder,
including r=0; there is no desired forcing-regularity certificate.
Codex AI; the separate AI-authored finite translated-product proof and
Mathlib actual finite derivative/sum/norm identities are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_scalar_product_top_jet_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f g : E→ℝ) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g)
    (Cf Cg a : NNReal) (ha : a≤1)
    (hF : HolderOnWith Cf a (iteratedFDeriv ℝ r f) K)
    (hG : HolderOnWith Cg a (iteratedFDeriv ℝ r g) K) :
    ∃ C : NNReal,HolderOnWith C a
      (iteratedFDeriv ℝ r (fun x => f x*g x)) K := by
  obtain ⟨Mf,Af,hFCap,hFH⟩ :=
    exists_actual_Ck_compact_convex_all_jet_holder_budgets r K hK hConv f hf Cf a ha hF
  obtain ⟨Mg,Ag,hGCap,hGH⟩ :=
    exists_actual_Ck_compact_convex_all_jet_holder_budgets r K hK hConv g hg Cg a ha hG
  let B := ContinuousLinearMap.mul ℝ ℝ
  have h := actual_finite_bilinear_top_jet_holder_of_all_jet_bounds
    r B K f g hf hg Af Ag Mf Mg a hFH hGH hFCap hGCap
  refine ⟨‖B‖₊*(∑ j∈Finset.range (r+1),(r.choose j : NNReal))*(Af*Mg+Mf*Ag),?_⟩
  simpa only [B,ContinuousLinearMap.mul_apply'] using h

theorem exists_actual_finite_classical_commutator_top_jet_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (Da : Fin n→Fin n→E→ℝ) (Df G : Fin n→E→ℝ)
    (hDa : ∀ i j,ContDiff ℝ r (Da i j))
    (hDf : ∀ i,ContDiff ℝ r (Df i))
    (hG : ∀ j,ContDiff ℝ r (G j))
    (Ca Cf Cg a : NNReal) (ha : a≤1)
    (hDaTop : ∀ i j,HolderOnWith Ca a (iteratedFDeriv ℝ r (Da i j)) K)
    (hDfTop : ∀ i,HolderOnWith Cf a (iteratedFDeriv ℝ r (Df i)) K)
    (hGTop : ∀ j,HolderOnWith Cg a (iteratedFDeriv ℝ r (G j)) K) :
    ∃ C : NNReal,∀ i,
      ContDiff ℝ r (fun x => Df i x-∑ j,Da i j x*G j x) ∧
      HolderOnWith C a (iteratedFDeriv ℝ r
        (fun x => Df i x-∑ j,Da i j x*G j x)) K := by
  classical
  have hProd (i j : Fin n) :=
    exists_actual_finite_scalar_product_top_jet_holder
      r K hK hConv (Da i j) (G j) (hDa i j) (hG j) Ca Cg a ha (hDaTop i j) (hGTop j)
  choose Cp hPH using hProd
  have hP (i j : Fin n) : ContDiff ℝ r (fun x => Da i j x*G j x) :=
    (hDa i j).mul (hG j)
  have hSum (i : Fin n) : ContDiff ℝ r (fun x => ∑ j,Da i j x*G j x) :=
    by simpa using ContDiff.sum (s := Finset.univ) (fun j _ => hP i j)
  have hJet (i : Fin n) (x : E) :
      iteratedFDeriv ℝ r (fun y => Df i y-∑ j,Da i j y*G j y) x=
      iteratedFDeriv ℝ r (Df i) x-
        ∑ j,iteratedFDeriv ℝ r (fun y => Da i j y*G j y) x := by
    rw [fun_iteratedFDeriv_sub_apply (hDf i).contDiffAt (hSum i).contDiffAt]
    congr 1
    simpa using iteratedFDeriv_fun_sum_apply (u := Finset.univ)
      (fun j _ => (hP i j).contDiffAt (x := x))
  have hEach (i : Fin n) : HolderOnWith (Cf+∑ j,Cp i j) a
      (iteratedFDeriv ℝ r (fun x => Df i x-∑ j,Da i j x*G j x)) K := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    let d := dist x y^(a : ℝ)
    have hf : ‖iteratedFDeriv ℝ r (Df i) x-iteratedFDeriv ℝ r (Df i) y‖≤(Cf : ℝ)*d := by
      simpa only [dist_eq_norm,d] using (hDfTop i).dist_le hx hy
    have hp (j : Fin n) :
        ‖iteratedFDeriv ℝ r (fun z => Da i j z*G j z) x-
          iteratedFDeriv ℝ r (fun z => Da i j z*G j z) y‖≤(Cp i j : ℝ)*d := by
      simpa only [dist_eq_norm,d] using (hPH i j).dist_le hx hy
    rw [hJet i x,hJet i y]
    calc
      _=‖(iteratedFDeriv ℝ r (Df i) x-iteratedFDeriv ℝ r (Df i) y)-
          ∑ j,(iteratedFDeriv ℝ r (fun z => Da i j z*G j z) x-
            iteratedFDeriv ℝ r (fun z => Da i j z*G j z) y)‖ := by
        congr 1
        rw [Finset.sum_sub_distrib]
        abel
      _≤‖iteratedFDeriv ℝ r (Df i) x-iteratedFDeriv ℝ r (Df i) y‖+
          ‖∑ j,(iteratedFDeriv ℝ r (fun z => Da i j z*G j z) x-
            iteratedFDeriv ℝ r (fun z => Da i j z*G j z) y)‖ := norm_sub_le _ _
      _≤(Cf : ℝ)*d+∑ j,(Cp i j : ℝ)*d :=
        add_le_add hf ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hp j)))
      _=((Cf+∑ j,Cp i j : NNReal) : ℝ)*d := by
        push_cast
        simp only [add_mul,Finset.sum_mul]
  let C : NNReal := ∑ i,(Cf+∑ j,Cp i j)
  refine ⟨C,fun i => ⟨(hDf i).sub (hSum i),?_⟩⟩
  apply (hEach i).mono_const
  exact Finset.single_le_sum (fun j _ => (by positivity : (0 : NNReal)≤Cf+∑ t,Cp j t))
    (Finset.mem_univ i)

end WeightedCalderon.CriticalRegularity
