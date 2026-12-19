module

public import NativeBoundedSuperlevel
public import NativeShiftedSuperlevelMeasure
public import NativeSuperlevelSobolev

/-!
# Actual bounded native states give the full superlevel-measure Sobolev bound

The genuine changed-coefficient weak test and true bounded-load Sobolev
gain are combined with actual positive-part tail norms. The final bound
retains both the squared level height and the linear forcing-height term,
times the actual literal superlevel measure. No tail or Sobolev norm
estimate is supplied. This is the quantitative native input for the
upper-drop iteration of bounded signed normalized gradient coordinates.
Author: Codex AI; reuse the previously checked
native graph, measure and zero-boundary Sobolev theorems.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_uniform_bounded_superlevel_sobolev_measure_bound {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {qGain : ENNReal} (hq2 : 2 ≤ qGain)
    (hq : qGain ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ A B : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∀ (f : DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V), IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n V, ‖f x‖ ≤ M) →
      ∀ H k : ℝ, k ≤ H → (∀ᵐ x ∂domainMeasure n V, wkpBaseCoordinateCLM u x ≤ H) →
      (∀ i j, ∀ᵐ x ∂domainMeasure n V,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)
      let v := cutoffH1ToH10 hV.isOpen η hη T
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) qGain (domainMeasure n V) ∧
      α^2 * (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) qGain (domainMeasure n V)).toReal^2 ≤
        C^2 * ((8*(∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
          2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(H-k)^2+
          4*α*‖testFunctionLpTop (Ω := V) η‖^2*M*(H-k))*
            (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_changed_superlevel_cutoff_sobolev_sq_le hWb hq2 hq
  refine ⟨C,hC,?_⟩
  intro V hV hVW A B hBnorm hBell f u hu M hM hf H k hk hupper hmatch η hη
  obtain ⟨hmem,hs⟩ := hSob V hVW A B α hBell f u hu M hM hf k hmatch η hη
  have hmeasure := native_shifted_superlevel_measure_identity u k
  rw [hmeasure] at hs
  obtain ⟨hTail,hTailSq⟩ := native_superlevel_tail_norm_of_upper_bound u H k hk hupper
  let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)
  let e := (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x}
  let c0 := 8*(∑ i : Fin n,∑ j : Fin n,‖B i j‖*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
    2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2
  let c1 := 8*(∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
    2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2
  let cF := 4*α*‖testFunctionLpTop (Ω := V) η‖^2*M
  have he : 0 ≤ e := measureReal_nonneg
  have hcoef1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hsum : (∑ i : Fin n,∑ j : Fin n,‖B i j‖*‖partialTestFunctionLpTop (Ω := V) η i‖) ≤
      ∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖ :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (hBnorm i j) (norm_nonneg _)))
  have hsquare := pow_le_pow_left₀
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))) hsum 2
  have hcoef : c0 ≤ c1 := by dsimp only [c0,c1]; nlinarith only [hsquare]
  have hfirst : c0*‖wkpBaseCoordinateCLM T‖^2 ≤ c1*((H-k)^2*e) :=
    mul_le_mul hcoef hTailSq (sq_nonneg _) hcoef1
  have hF : 0 ≤ cF := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hα.le) (sq_nonneg _)) hM
  have hehalf : e^(1/2 : ℝ)*e^(1/2 : ℝ)=e := by
    rw [← sq,← Real.sqrt_eq_rpow,Real.sq_sqrt he]
  have hforce : cF*e^(1/2 : ℝ)*‖wkpBaseCoordinateCLM T‖ ≤ cF*(H-k)*e := by
    calc
      _ ≤ cF*e^(1/2 : ℝ)*((H-k)*e^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hTail (mul_nonneg hF (Real.rpow_nonneg he _))
      _ = cF*(H-k)*(e^(1/2 : ℝ)*e^(1/2 : ℝ)) := by ring
      _ = _ := by rw [hehalf]
  refine ⟨hmem,?_⟩
  have hinner : c0*‖wkpBaseCoordinateCLM T‖^2+cF*e^(1/2 : ℝ)*‖wkpBaseCoordinateCLM T‖ ≤
      (c1*(H-k)^2+cF*(H-k))*e := (add_le_add hfirst hforce).trans_eq (by ring)
  have hscaled := mul_le_mul_of_nonneg_left hinner (sq_nonneg C)
  exact (hs.trans hscaled).trans_eq (by dsimp only [c1,cF,e]; ring)


end WeightedCalderon.CriticalRegularity
