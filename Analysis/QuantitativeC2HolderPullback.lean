module
public import QuantitativeHolderFDerivChain
public import QuantitativeBilinearJetNorm
public import ActualJetNormIsometries
public import Mathlib.Analysis.Calculus.MeanValue

/-! A bounded TRUE C2,alpha pullback operator. The inner map g and its
actual first-derivative jet bounds are FIXED BEFORE the unknown outer f.
The outer f is ONLY C2 with genuine D2 Holder, not C3. One K before every
f/M bounds ALL actual jets through2 and the actual D2 Holder cost by K*M.
Thus the bound is LINEAR in the full unknown C2,alpha norm, as needed for
equivalence of genuine smooth boundary atlas norms.
Codex AI; attributed actual chain/mean-value,
curry isometries and reviewed quantitative bilinear jet proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_C2_holder_pullback_constant
    {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → E) (hg : ContDiff ℝ 2 g)
    (Mg Cg a : ℝ≥0) (ha : a≤1)
    (hGCap : ∀ j≤1,∀ x,‖iteratedFDeriv ℝ j (fderiv ℝ g) x‖≤(Mg : ℝ))
    (hGHolder : ∀ j≤1,HolderWith Cg a (iteratedFDeriv ℝ j (fderiv ℝ g))) :
    ∃ K : ℝ≥0,0<K ∧ ∀ (f : E → F),ContDiff ℝ 2 f → ∀ M : ℝ≥0,
      (∀ j≤2,∀ y,‖iteratedFDeriv ℝ j f y‖≤(M : ℝ)) →
      HolderWith M a (iteratedFDeriv ℝ 2 f) →
      ContDiff ℝ 2 (f ∘ g) ∧
      (∀ j≤2,∀ x,‖iteratedFDeriv ℝ j (f ∘ g) x‖≤((K*M : ℝ≥0) : ℝ)) ∧
      HolderWith (K*M) a (iteratedFDeriv ℝ 2 (f ∘ g)) := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] E) := inferInstance
  letI : NormedSpace ℝ (X →L[ℝ] E) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (X →L[ℝ] F) := inferInstance
  let B : (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ X E F
  obtain ⟨KA,hKA⟩ := exists_uniform_actual_holder_fderiv_chain_constant
    (X := X) (E := E) (F := E →L[ℝ] F)
  let Q : ℝ≥0 := ∑ j∈Finset.range (1+1),(Nat.choose 1 j : ℝ≥0)
  let CA : ℝ≥0 := Mg+2+KA*(Cg+Mg*Mg^(a : ℝ))
  let CN : ℝ≥0 := ‖B‖₊*Q*(1+Mg)*Mg
  let CH : ℝ≥0 := ‖B‖₊*Q*(CA*Mg+(1+Mg)*Cg)
  let K : ℝ≥0 := 1+Mg+CN+CH
  have hOneK : 1≤K := by
    dsimp only [K]
    exact (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤Mg)).trans
      ((le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤CN)).trans
        (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤CH)))
  have hMgK : Mg≤K := by
    dsimp only [K]
    exact (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0)≤1)).trans
      ((le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤CN)).trans
        (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤CH)))
  have hCNK : CN≤K := by
    dsimp only [K]
    exact (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0)≤1+Mg)).trans
      (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤CH))
  have hCHK : CH≤K := by
    dsimp only [K]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨K,lt_of_lt_of_le (by norm_num) hOneK,?_⟩
  intro f hf M hFCap hFTop
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hG1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hDGCap (x : X) : ‖fderiv ℝ g x‖≤(Mg : ℝ) := by
    simpa only [actual_norm_iteratedFDeriv_zero] using hGCap 0 (by norm_num) x
  have hDFCap (y : E) : ‖fderiv ℝ f y‖≤(M : ℝ) := by
    simpa only [actual_norm_iteratedFDeriv_one] using hFCap 1 (by norm_num) y
  have hDDFCap (y : E) : ‖fderiv ℝ (fderiv ℝ f) y‖≤(M : ℝ) := by
    simpa only [actual_norm_iteratedFDeriv_two] using hFCap 2 (by norm_num) y
  have hLipG : LipschitzWith Mg g :=
    lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by norm_num))
      (fun x => by exact_mod_cast hDGCap x)
  have hLipDF : LipschitzWith M (fderiv ℝ f) :=
    lipschitzWith_of_nnnorm_fderiv_le (hDf.differentiable (by norm_num))
      (fun y => by exact_mod_cast hDDFCap y)
  have hDGH : HolderOnWith Cg a (fderiv ℝ g) univ :=
    (actual_holderOn_iteratedFDeriv_zero_iff (fderiv ℝ g) univ Cg a).mp
      ((hGHolder 0 (by norm_num)).holderOnWith univ)
  have hDDFH : HolderWith M a (fderiv ℝ (fderiv ℝ f)) :=
    actual_holderWith_second_fderiv_of_iteratedFDeriv_two f M a hFTop
  let A : X → E →L[ℝ] F := fun x => fderiv ℝ f (g x)
  have hA : ContDiff ℝ 1 A := hDf.comp hG1
  have hAValue (x : X) : ‖A x‖≤(M : ℝ) := hDFCap (g x)
  have hANorm (x : X) : ‖fderiv ℝ A x‖≤(M : ℝ)*(Mg : ℝ) := by
    have hDA : fderiv ℝ A x=
        (fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x) :=
      ((hDf.differentiable (by norm_num) (g x)).hasFDerivAt.comp x
        (hG1.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [hDA]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDDFCap (g x)) (hDGCap x) (norm_nonneg _) M.coe_nonneg)
  have hACap : ∀ j≤1,∀ x,‖iteratedFDeriv ℝ j A x‖≤
      ((M*(1+Mg) : ℝ≥0) : ℝ) := by
    intro j hj x
    interval_cases j
    · rw [actual_norm_iteratedFDeriv_zero]
      apply (hAValue x).trans
      simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
      nlinarith only [M.coe_nonneg,Mg.coe_nonneg]
    · rw [actual_norm_iteratedFDeriv_one]
      apply (hANorm x).trans
      simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
      nlinarith only [M.coe_nonneg]
  have hA0 : HolderOnWith (M*CA) a (iteratedFDeriv ℝ 0 A) univ := by
    have hALip : LipschitzWith (M*Mg) A := hLipDF.comp hLipG
    have hAH := holderWith_of_bounded_lipschitz A (M*Mg) M a ha hALip hAValue
    have hCost : M*Mg+2*M≤M*CA := by
      calc
        _=M*(Mg+2) := by ring
        _≤_ := mul_le_mul_of_nonneg_left
          (by dsimp only [CA];exact le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (actual_holderOn_iteratedFDeriv_zero_iff A univ (M*CA) a).mpr
      ((hAH.holderOnWith univ).mono_const hCost)
  have hA1 : HolderOnWith (M*CA) a (iteratedFDeriv ℝ 1 A) univ := by
    have hH : HolderOnWith (KA*(M*Cg+Mg*(M*Mg^(a : ℝ)))) a (fderiv ℝ A) univ :=
      hKA univ (fderiv ℝ f) g hDf hG1 M Cg M Mg Mg a hLipG hDDFH
        hDGH hDDFCap (fun x _ => hDGCap x)
    have hCost : KA*(M*Cg+Mg*(M*Mg^(a : ℝ)))≤M*CA := by
      calc
        _=M*(KA*(Cg+Mg*Mg^(a : ℝ))) := by ring
        _≤_ := mul_le_mul_of_nonneg_left
          (by dsimp only [CA];exact le_add_of_nonneg_left (by positivity)) (by positivity)
    exact (actual_holderOn_fderiv_iff_iteratedFDeriv_one A univ _ a).mp
      (hH.mono_const hCost)
  have hAH : ∀ j≤1,HolderOnWith (M*CA) a (iteratedFDeriv ℝ j A) univ := by
    intro j hj
    interval_cases j
    · exact hA0
    · exact hA1
  have hChain : fderiv ℝ (f ∘ g)=fun x => B (A x) (fderiv ℝ g x) := by
    funext x
    exact ((hf.differentiable (by norm_num) (g x)).hasFDerivAt.comp x
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have hProduct := actual_finite_bilinear_top_jet_holder_of_all_jet_bounds
    1 B univ A (fderiv ℝ g) hA hDg (M*CA) Cg (M*(1+Mg)) Mg a hAH
      (fun j hj => (hGHolder j hj).holderOnWith univ)
      (fun j hj x _ => hACap j hj x) (fun j hj x _ => hGCap j hj x)
  have hCostH : ‖B‖₊*Q*((M*CA)*Mg+(M*(1+Mg))*Cg)=M*CH := by
    dsimp only [CH]
    ring
  change HolderOnWith (‖B‖₊*Q*((M*CA)*Mg+(M*(1+Mg))*Cg)) a
    (iteratedFDeriv ℝ 1 (fun x => B (A x) (fderiv ℝ g x))) univ at hProduct
  rw [hCostH,←hChain] at hProduct
  have hTop : HolderOnWith (M*CH) a (iteratedFDeriv ℝ 2 (f ∘ g)) univ :=
    (actual_holderOn_iteratedFDeriv_fderiv_iff 1 (f ∘ g) univ (M*CH) a).mp hProduct
  have hCostN : ‖B‖₊*Q*(M*(1+Mg))*Mg=M*CN := by
    dsimp only [CN]
    ring
  have hCap2 (x : X) : ‖iteratedFDeriv ℝ 2 (f ∘ g) x‖≤((M*CN : ℝ≥0) : ℝ) := by
    have hb := actual_bilinear_jet_norm_bound 1 B A (fderiv ℝ g) hA hDg x
      (M*(1+Mg)) Mg (fun j hj => hACap j hj x) (fun j hj => hGCap j hj x)
    change ‖iteratedFDeriv ℝ 1 (fun y => B (A y) (fderiv ℝ g y)) x‖≤
      ((‖B‖₊*Q*(M*(1+Mg))*Mg : ℝ≥0) : ℝ) at hb
    rw [hCostN,←hChain] at hb
    rw [←actual_norm_iteratedFDeriv_fderiv 1 (f ∘ g) x]
    exact hb
  have hBoundMul (d : ℝ≥0) (hd : d≤K) : ((M*d : ℝ≥0) : ℝ)≤((K*M : ℝ≥0) : ℝ) := by
    exact_mod_cast (by simpa only [mul_comm K M] using mul_le_mul_of_nonneg_left hd M.coe_nonneg)
  refine ⟨hf.comp hg,?_,holderOnWith_univ.mp (hTop.mono_const ?_)⟩
  · intro j hj x
    interval_cases j
    · rw [actual_norm_iteratedFDeriv_zero]
      have hv : ‖f (g x)‖ ≤ (M : ℝ) := by
        simpa only [actual_norm_iteratedFDeriv_zero] using hFCap 0 (by norm_num) (g x)
      exact hv.trans (by simpa only [mul_one] using hBoundMul 1 hOneK)
    · rw [actual_norm_iteratedFDeriv_one,hChain]
      change ‖(fderiv ℝ f (g x)).comp (fderiv ℝ g x)‖≤_
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hDFCap (g x)) (hDGCap x) (norm_nonneg _) M.coe_nonneg)).trans
          (by simpa only [NNReal.coe_mul] using hBoundMul Mg hMgK)
    · exact (hCap2 x).trans (hBoundMul CN hCNK)
  · simpa only [mul_comm K M] using mul_le_mul_of_nonneg_left hCHK M.coe_nonneg

end WeightedCalderon.CriticalRegularity
