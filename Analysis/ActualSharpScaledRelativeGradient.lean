module
public import ActualSharpLocalScaledClassicalReading
public import C1RelativeGradientAdjoint
public import ActualBilinearEuclideanCoordinateExpansion
/-! The literal relative gradient uses Mathlib's actual gradient.
A finite Euclidean coordinate estimate turns the SAME sharp C2
reading into the sharp h^(-dimension/2) bound, without exponent loss.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem (Space)
open WeightedCalderon.CompactTest WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_relativeGradient_norm_le
    {n : ℕ} (h : ℝ) (hh : 0 ≤ h) (a : Fin n)
    (f : Space n→ℝ) (x : Space n) (B : ℝ)
    (hValue : |f x| ≤ B)
    (hPartial : ∀ i : Fin n,h*|PDE.partialDeriv i f x| ≤ B) :
    ‖relativeGradient a h f x‖ ≤ ((n:ℝ)+1)*B := by
  classical
  have hCoord (i : Fin n) : coordinateDerivative i f x=PDE.partialDeriv i f x := by
    simp only [coordinateDerivative,PDE.partialDeriv,EuclideanSpace.basisFun_apply]
  have hBasis (i : Fin n) : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖=1 := by simp
  have hTerm (i : Fin n) :
      ‖((h • gradient f x) i) • EuclideanSpace.basisFun (Fin n) ℝ i‖ ≤ B := by
    simpa only [norm_smul,hBasis,Real.norm_eq_abs,mul_one,PiLp.smul_apply,
      smul_eq_mul,abs_mul,abs_of_nonneg hh,gradient_coordinate_eq,hCoord] using hPartial i
  have hGrad : ‖h • gradient f x‖ ≤ (n:ℝ)*B := by
    calc
      ‖h • gradient f x‖ =
          ‖∑ i : Fin n,((h • gradient f x) i) • EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
        congrArg norm (WeightedCalderon.actual_euclidean_coordinate_expansion _)
      _ ≤ ∑ i : Fin n,
          ‖((h • gradient f x) i) • EuclideanSpace.basisFun (Fin n) ℝ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n,B := Finset.sum_le_sum (fun i _ => hTerm i)
      _ = (n:ℝ)*B := by simp
  calc
    ‖relativeGradient a h f x‖ ≤
        ‖f x • EuclideanSpace.basisFun (Fin n) ℝ a‖+‖h • gradient f x‖ :=
      norm_add_le _ _
    _ = |f x|+‖h • gradient f x‖ := by rw [norm_smul,hBasis,Real.norm_eq_abs,mul_one]
    _ ≤ B+(n:ℝ)*B := add_le_add hValue hGrad
    _ = _ := by ring

theorem exists_actual_sharp_local_scaled_relativeGradient_reading
    {n k : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hk : (n:ℝ)<2*(k:ℝ)) (hm : 3+n/2 ≤ k+1) :
    ∃ C : ℝ,0<C ∧ ∀ U : WkpSpaceOn n (k+1) 2 Ω,
      ∃ f : (ℝ^n)→ℝ,ContDiff ℝ 2 f ∧
        f=ᵐ[domainMeasure n V] baseRepresentative U ∧
        ∀ h : ℝ,0<h → h ≤ 1 → ∀ a : Fin n,∀ x : ℝ^n,
          ‖relativeGradient a h f x‖ ≤
            C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U := by
  obtain ⟨CF,hCF,hReader⟩ :=
    exists_actual_sharp_local_scaled_C2_reading hΩ hV hVc hVΩ hk hm
  refine ⟨((n:ℝ)+1)*CF,mul_pos (by positivity) hCF,?_⟩
  intro U
  obtain ⟨f,hf,hRep,hBound⟩ := hReader U
  refine ⟨f,hf,hRep,?_⟩
  intro h hh hh1 a x
  have hb := hBound h hh hh1 x
  exact (actual_relativeGradient_norm_le h hh.le a f x _ hb.1 hb.2).trans_eq (by ring)

end WeightedCalderon.Profile
end
