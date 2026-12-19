module
public import ActualSmoothDomainPrescribedGradientCompactAssembly
public import PDE.FDeriv.Operators
import Mathlib.Tactic
/-! Genuine local classical derivative/Holder fields assemble one full
closed Holder derivative field. The finite cover/partition is constructed,
then true open AE/continuity identifies the SAME classical derivative at
EVERY interior point. No global H2, overlap or extension certificate is
assumed. Codex AI; Physical compact reading assembly and Mathlib reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_closed_holder_derivative_of_local_classical_fields
    (Ω K : Set E) (hΩ : IsOpen Ω) (hK : IsCompact K) (hΩK : Ω⊆K)
    (G : Fin n→E→ℝ) {γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hLocal : ∀ P∈K,∃ (r : ℝ) (C : ℝ≥0) (F : Fin n→Fin n→E→ℝ),
      0<r ∧
      (∀ i j,HolderOnWith C γ (F i j) (K∩closedBall P r)) ∧
      ∀ i,ContDiffOn ℝ 1 (G i) (Ω∩ball P r) ∧
        ∀ x∈Ω∩ball P r,HasFDerivAt (G i)
          (∑ j,F i j x • (EuclideanSpace.proj j : E→L[ℝ] ℝ)) x) :
    ∃ (C : ℝ≥0) (H : Fin n→Fin n→E→ℝ),
      (∀ i j,ContinuousOn (H i j) K) ∧
      (∀ i j,HolderOnWith C γ (H i j) K) ∧
      (∀ i,ContDiffOn ℝ 1 (G i) Ω) ∧
      ∀ i x,x∈Ω → HasFDerivAt (G i)
        (∑ j,H i j x • (EuclideanSpace.proj j : E→L[ℝ] ℝ)) x := by
  classical
  let Raw (i j : Fin n) (x : E) := fderiv ℝ (G i) x (EuclideanSpace.single j 1)
  have hAxis (a : Fin n→ℝ) (j : Fin n) :
      (∑ k,a k • (EuclideanSpace.proj k : E→L[ℝ] ℝ))
        (EuclideanSpace.single j 1)=a j := by
    simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,EuclideanSpace.proj]
  have hRawRead (P : E) (r : ℝ) (F : Fin n→Fin n→E→ℝ)
      (hD : ∀ i x,x∈Ω∩ball P r → HasFDerivAt (G i)
        (∑ j,F i j x • (EuclideanSpace.proj j : E→L[ℝ] ℝ)) x) :
      ∀ i j,F i j =ᵐ[volume.restrict (Ω∩ball P r)] Raw i j := by
    intro i j
    filter_upwards [ae_restrict_mem (hΩ.inter isOpen_ball).measurableSet] with x hx
    change F i j x=fderiv ℝ (G i) x (EuclideanSpace.single j 1)
    rw [(hD i x hx).fderiv,hAxis]
  have hEach (i : Fin n) :
      ∃ (C : ℝ≥0) (H : Fin n→E→ℝ),
        (∀ j,ContinuousOn (H j) K) ∧ (∀ j,HolderOnWith C γ (H j) K) ∧
        ∀ j,H j =ᵐ[volume.restrict Ω] Raw i j := by
    apply exists_actual_holder_reading_on_compact_of_pointwise_local_readings
      Ω K hΩ hK hΩK (Raw i) hγ0 hγ1
    intro P hPK
    obtain ⟨r,C,F,hr,hFH,hD⟩ := hLocal P hPK
    exact ⟨r,C,F i,hr,hFH i,hRawRead P r F (fun i x hx => (hD i).2 x hx) i⟩
  choose cost H hHC hHH hAE using hEach
  let C : ℝ≥0 := ∑ i,cost i
  have hG1 (i : Fin n) : ContDiffOn ℝ 1 (G i) Ω := by
    intro x hx
    obtain ⟨r,_C,_F,hr,_hFH,hD⟩ := hLocal x (hΩK hx)
    exact ((hD i).1.contDiffAt
      ((hΩ.inter isOpen_ball).mem_nhds ⟨hx,mem_ball_self hr⟩)).contDiffWithinAt
  refine ⟨C,H,hHC,?_,hG1,?_⟩
  · intro i j
    exact (hHH i j).mono_const
      (Finset.single_le_sum (fun i hi => show (0 : ℝ≥0)≤cost i from zero_le)
        (Finset.mem_univ i))
  · intro i x hx
    obtain ⟨r,_C,F,hr,hFH,hD⟩ := hLocal x (hΩK hx)
    let O := Ω∩ball x r
    have hO : IsOpen O := hΩ.inter isOpen_ball
    have hxO : x∈O := ⟨hx,mem_ball_self hr⟩
    have hFRead := hRawRead x r F (fun i y hy => (hD i).2 y hy)
    have hEq (j : Fin n) : EqOn (H i j) (F i j) O := by
      have hHR : H i j =ᵐ[volume.restrict O] Raw i j :=
        ae_restrict_of_ae_restrict_of_subset
          (show O⊆Ω from inter_subset_left) (hAE i j)
      have hLoc : H i j =ᵐ[volume.restrict O] F i j := Filter.EventuallyEq.trans hHR (Filter.EventuallyEq.symm (hFRead i j))
      exact MeasureTheory.Measure.eqOn_open_of_ae_eq hLoc hO
        ((hHC i j).mono (fun y hy => hΩK hy.1))
        (((hFH i j).continuousOn hγ0).mono
          (fun y hy => ⟨hΩK hy.1,ball_subset_closedBall hy.2⟩))
    have hMatrix :
        (∑ j,H i j x • (EuclideanSpace.proj j : E→L[ℝ] ℝ))=
          ∑ j,F i j x • (EuclideanSpace.proj j : E→L[ℝ] ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hEq j hxO]
    rw [hMatrix]
    exact (hD i).2 x hxO
end WeightedCalderon.CriticalRegularity
