module
public import ActualPhysicalScaledSobolevNonlinearity
/-! D139 uses the Hilbert sum of ALL vector components, not the Pi maximum.
Inverse dilation is performed on each genuine whole Sobolev graph. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Semiclassical
open Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_finite_vector_sqrt_bound {d : ℕ} (s : Fin d → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hs : ∀ i,0 ≤ s i) (hb : ∀ i,s i ≤ A) :
    Real.sqrt (∑ i,(s i)^2) ≤ ((d : ℝ)+1)*A := by
  have hSum : (∑ i,(s i)^2) ≤ (d : ℝ)*A^2 := by
    calc
      _ ≤ ∑ _i : Fin d,A^2 := Finset.sum_le_sum (fun i _ => by
        nlinarith [hs i,hb i])
      _ = _ := by simp
  have hd : (d : ℝ) ≤ ((d : ℝ)+1)^2 := by
    nlinarith [sq_nonneg (d : ℝ),Nat.cast_nonneg (α:=ℝ) d]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (d : ℝ)*A^2 := hSum
    _ ≤ ((d : ℝ)+1)^2*A^2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg A)
    _ = _ := by ring

theorem actual_unrescaled_vector_sobolev_quadratic_difference
    {n a b d : ℕ} [NeZero d] (h : ℝ) (hh : 0 < h)
    (N : WkpSpaceOn n a 2 univ → Fin d → WkpSpaceOn n b 2 univ)
    (L delta : ℝ) (hL : 0 ≤ L)
    (hN : ∀ rho : ℝ,0 ≤ rho → rho ≤ delta →
      ∀ A B : WkpSpaceOn n a 2 univ,‖A‖ ≤ rho → ‖B‖ ≤ rho →
        ‖N A-N B‖ ≤ L*rho*‖A-B‖)
    (U V : WkpSpaceOn n a 2 univ)
    (hSmall : h^(-(n : ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)
      ≤ delta) :
    Real.sqrt (∑ i : Fin d,
      (scaledHilbertNorm h
        (actualUnrescaledSobolevMap h hh (fun A => N A i) U-
          actualUnrescaledSobolevMap h hh (fun A => N A i) V))^2) ≤
      (((d : ℝ)+1)*L)*h^(-(n : ℝ)/2)*
        (scaledHilbertNorm h U+scaledHilbertNorm h V)*
          scaledHilbertNorm h (U-V) := by
  let A := L*h^(-(n : ℝ)/2)*
    (scaledHilbertNorm h U+scaledHilbertNorm h V)*scaledHilbertNorm h (U-V)
  have hA : 0 ≤ A := by
    dsimp [A,scaledHilbertNorm]
    positivity
  have hi (i : Fin d) :
      scaledHilbertNorm h
        (actualUnrescaledSobolevMap h hh (fun A => N A i) U-
          actualUnrescaledSobolevMap h hh (fun A => N A i) V) ≤ A := by
    apply actual_unrescaled_sobolev_map_quadratic_difference h hh _ L delta hL
      (fun rho hr hrd A B hA hB =>
        (norm_le_pi_norm (N A-N B) i).trans (hN rho hr hrd A B hA hB))
      U V hSmall
  calc
    _ ≤ ((d : ℝ)+1)*A :=
      actual_finite_vector_sqrt_bound _ A hA (fun _ => Real.sqrt_nonneg _) hi
    _ = _ := by dsimp [A]; ring

end WeightedCalderon.Semiclassical
end
