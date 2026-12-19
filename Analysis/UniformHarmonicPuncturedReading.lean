module
public import UniformHarmonicDistributionReadings
public import NativeBoundedReadingOrderZero
public import NativeContinuousDistributionReading
import Mathlib.Tactic

/-! A uniformly bounded genuine annular reading of harmonic native distributions
gives a uniform value bound for their punctured continuous readings near the
pole cap. Smooth readings and the order-zero annular budget are constructed;
no across-pole function representation or harmonic regularity is assumed.
New assembly: Codex AI; previously attributed genuine native
H1 reconstruction, elliptic regularity and fixed-stage estimates are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open SobolevSpace.GraphSpace
open scoped ContDiff Topology ENNReal Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_uniform_harmonic_punctured_reading_bound
    (Ω O : Opens E) (hOΩ : O ≤ Ω)
    (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {alpha : ℝ}
    (hA : AEUniformlyElliptic A alpha)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x = a j i x)
    (hArep : ∀ i j,(A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (hOK : (O : Set E) ⊆ (K : Set E))
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (U : Set E) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U,Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (chi : E → ℝ) (hchi : ContDiff ℝ ∞ chi) (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ⊆ V)
    (W : Set E) (hW : IsOpen W) (hOW : (O : Set E) ⊆ W)
    (hchiW : ∀ x ∈ W,chi =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport chi \ W ⊆ (L : Set E))
    (Q : Set E) (hQc : IsCompact Q) (hQO : Q ⊆ (O : Set E))
    (hposO : ∀ x ∈ (O : Set E),Matrix.PosDef (fun i j => a i j x))
    (T : ∀ q ∈ Q,𝓓'(Ω,ℝ)) (H : E × E → ℝ)
    (hH : ∀ q ∈ Q,ContinuousOn (fun x => H (x,q)) (V \ {q}))
    (hHarmonic : ∀ q (hq : q ∈ Q) (psi : 𝓓(Ω,ℝ)),
      T q hq (matrixTestOperator a ha Ω psi) = 0)
    (hReading : ∀ q (hq : q ∈ Q),
      (T q hq).comp (TestFunction.monoCLM ℝ :
        𝓓(⟨V \ {q},hV.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun ⟨V \ {q},hV.sdiff isClosed_singleton⟩
        (fun x => H (x,q)) (volume.restrict (V \ {q})) ⊤)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ q ∈ Q,∀ x ∈ (L : Set E),|H (x,q)| ≤ M) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ q ∈ Q,∀ x ∈ Q,x ≠ q → |H (x,q)| ≤ C := by
  have hUΩ : U ⊆ (Ω : Set E) :=
    subset_closure.trans (hUV.trans (subset_closure.trans hVΩ))
  have hOV : (O : Set E) ⊆ V := by
    intro z hz
    apply hchiV
    apply subset_tsupport chi
    change chi z ≠ 0
    rw [(hchiW z (hOW hz)).self_of_nhds]
    norm_num
  have hLΩ : (L : Set E) ⊆ (Ω : Set E) := hLU.trans hUΩ
  obtain ⟨C,hC,hSmooth⟩ :=
    exists_harmonic_distribution_local_smooth_reading_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK
      V hV hVc hVΩ U hU hUc hUV hKU hpos L hLU
      chi hchi hchic hchiV W hW hOW hchiW hAnnulus
      0 0 Q hQc hQO hposO
  let B : ℝ := M * volume.real (L : Set E)
  have hB : 0 ≤ B := mul_nonneg hM measureReal_nonneg
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro q hq x hx hxq
  let R : Opens E := ⟨V \ {q},hV.sdiff isClosed_singleton⟩
  have hRΩ : R ≤ Ω := fun z hz => hVΩ (subset_closure hz.1)
  let Ua : Opens E := ⟨U,hU⟩
  have hUR : Ua ≤ R := by
    intro z hz
    refine ⟨hUV (subset_closure hz),?_⟩
    intro hzq
    have he : z = q := mem_singleton_iff.mp hzq
    exact (disjoint_left.mp hKU) (hOK (hQO hq)) (he ▸ hz)
  have hReadU : (T q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ua,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun Ua (fun z => H (z,q)) (volume.restrict U) ⊤ := by
    rw [← native_distribution_restrict_trans Ω R Ua hUR hRΩ (T q hq),
      hReading q hq]
    exact native_ofFun_restrict Ua R hUR _
      ((hH q hq).locallyIntegrableOn R.isOpen.measurableSet)
  obtain ⟨_,hFinite⟩ := nativeFiniteOrderBound_zero_of_bounded_reading
    Ua Ω hUΩ L hLU hLΩ (T q hq) (fun z => H (z,q))
      ((hH q hq).mono hUR |>.locallyIntegrableOn hU.measurableSet)
      hReadU M hM (hBound q hq)
  obtain ⟨v,hv,hPDE,hRep,hJet⟩ :=
    hSmooth (T q hq) B hB hFinite (hHarmonic q hq)
  let Oq : Opens E := ⟨(O : Set E) \ {q},O.isOpen.sdiff isClosed_singleton⟩
  have hOqO : Oq ≤ O := sdiff_subset
  have hOqR : Oq ≤ R := fun z hz => ⟨hOV hz.1,hz.2⟩
  have hRepV : (T q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(Oq,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun Oq v (volume.restrict (Oq : Set E)) ⊤ := by
    rw [← native_distribution_restrict_trans Ω O Oq hOqO hOΩ (T q hq),hRep]
    exact native_ofFun_restrict Oq O hOqO _
      (hv.continuousOn.locallyIntegrableOn O.isOpen.measurableSet)
  have hRepH : (T q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(Oq,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun Oq (fun z => H (z,q))
        (volume.restrict (Oq : Set E)) ⊤ := by
    rw [← native_distribution_restrict_trans Ω R Oq hOqR hRΩ (T q hq),
      hReading q hq]
    exact native_ofFun_restrict Oq R hOqR _
      ((hH q hq).locallyIntegrableOn R.isOpen.measurableSet)
  have he := native_continuous_function_distribution_injective Oq
    (fun z => H (z,q)) v ((hH q hq).mono hOqR)
    (hv.continuousOn.mono hOqO) (hRepH.symm.trans hRepV)
  have hxOq : x ∈ (Oq : Set E) := ⟨hQO hx,by simpa only [mem_singleton_iff] using hxq⟩
  have heq : H (x,q) = v x := he hxOq
  rw [heq]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hJet x hx

end WeightedCalderon.DistributionRegularity
