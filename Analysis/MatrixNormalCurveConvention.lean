module
public import LowerHalfspaceNormalCurve

/-! Matrix entry and reflected native-normal convention. Actual continuous linear
entry projections commute with genuine iterated derivatives. The local open-set
normal-curve theorem supplies the lower-halfspace reflection factor; no matrix
jet or extension certificate is supplied. New Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN Matrix
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem iteratedDeriv_matrix_entry {n : ℕ}
    (f : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (k : ℕ) (i j : Fin n) :
    (iteratedDeriv k f 0) i j = iteratedDeriv k (fun t => f t i j) 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (show (Fin n → ℝ) →L[ℝ] ℝ from ContinuousLinearMap.proj j).comp
      (show Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) from ContinuousLinearMap.proj i)
  have h := L.iteratedFDeriv_comp_left hf (i := k) (by simp)
  have hv := congrArg (fun T : ℝ [×k]→L[ℝ] ℝ => T (fun _ => (1 : ℝ))) h
  change iteratedDeriv k (fun t => f t i j) 0 = (iteratedDeriv k f 0) i j at hv
  exact hv.symm

theorem reflected_matrix_lower_normal_jets_eq
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (D : Set (P × ℝ)) (hD : IsOpen D)
    (A₁ A₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ D) (hA₂ : ContDiffOn ℝ ∞ A₂ D)
    (O : Set P) (hOD : O ×ˢ ({0} : Set ℝ) ⊆ D)
    (hEntry : ∀ (k : ℕ) (p : P),p ∈ O → ∀ i j,
      iteratedDeriv k (fun t => A₁ (p,t) i j) 0 =
        iteratedDeriv k (fun t => A₂ (p,t) i j) 0) :
    ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k (fun q : P × ℝ => A₁ (q.1,-q.2))
        (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k (fun q : P × ℝ => A₂ (q.1,-q.2))
        (lowerHalfSpace P) (p,0) (fun _ => (0,1)) := by
  intro k p hp
  have hpD : (p,(0 : ℝ))∈D := hOD ⟨hp,mem_singleton 0⟩
  have hLine : ContDiff ℝ ∞ (fun t : ℝ => (p,t)) :=
    contDiff_const.prodMk contDiff_id
  have h₁ : ContDiffAt ℝ ∞ (fun t : ℝ => A₁ (p,t)) 0 :=
    (hA₁.contDiffAt (hD.mem_nhds hpD)).comp 0 hLine.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun t : ℝ => A₂ (p,t)) 0 :=
    (hA₂.contDiffAt (hD.mem_nhds hpD)).comp 0 hLine.contDiffAt
  have hCurve : iteratedDeriv k (fun t => A₁ (p,t)) 0 =
      iteratedDeriv k (fun t => A₂ (p,t)) 0 := by
    ext i j
    rw [iteratedDeriv_matrix_entry _ h₁ k i j,
      iteratedDeriv_matrix_entry _ h₂ k i j]
    exact hEntry k p hp i j
  rw [lower_normal_reflection_eq_iteratedDeriv D hD A₁ hA₁ p hpD k,
    lower_normal_reflection_eq_iteratedDeriv D hD A₂ hA₂ p hpD k,hCurve]

end WeightedCalderon.InterfaceGluing
