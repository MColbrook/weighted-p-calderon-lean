module
public import LinearizedConductivityMetric
public import CollarSmoothTensorData

/-! A genuine smooth noncritical SCALAR constructs a smooth positive definite
extension of the ACTUAL original linearized tensor near a compact part of the
closed domain. The original weight is smooth only on its true open room near
the closure; positivity on the closure constructs the smaller positive room.
The scalar's actual gradient matches the original gradient representative
there. No desired coefficient extension, smooth tensor or ellipticity
certificate is supplied.
Codex AI, reusing attributed actual flux-derivative smoothness/positivity,
compact smooth SPD extension, compact ellipticity and native boundary calculus.
This finite construction does not itself supply original nonlinear infinity. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open Set Filter WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_actual_global_linearized_tensor_near_compact_original_gradient
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (a : X → X) (Ψ : X → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (O : Set X) (hO : IsOpen O) (hNoncritical : ∀ x∈O,gradient Ψ x≠0)
    (hGradient : EqOn (gradient Ψ) a (closure (D.carrier : Set X)∩O))
    (K : Set X) (hK : IsCompact K)
    (hKClosure : K⊆closure (D.carrier : Set X)) (hKO : K⊆O) :
    ∃ (V : Set X) (A : CalderonN.MetricField (m+1)) (c : ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆O ∧ CalderonN.SmoothMetric univ A ∧
      EqOn A (linearizedConductivity p γ a)
        (closure (D.carrier : Set X)∩V) ∧
      0<c ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A x) c) ∧
      (∀ k : ℕ,SobolevSpace.Boundary.HasContDiffGraphBoundary k
        (D.carrier : Set X)) ∧
      ∀ (k : ℕ) (i j : Fin (m+1)),ContDiffUpToBoundary k
        (fun x => A x i j) (D.carrier : Set X) := by
  obtain ⟨U,hClosureU,hγSmooth⟩ := hγ.1
  let W : Set X := (U : Set X)∩{x | 0<γ x}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hContinuous : ContinuousAt γ x :=
      hγSmooth.continuousOn.continuousAt (U.isOpen.mem_nhds hx.1)
    exact inter_mem (U.isOpen.mem_nhds hx.1)
      (hContinuous.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  let S : Set X := O∩W
  have hS : IsOpen S := hO.inter hW
  have hKS : K⊆S := by
    intro x hx
    exact ⟨hKO hx,hClosureU (hKClosure hx),hγ.2 x (hKClosure hx)⟩
  have hGradSmooth : ContDiff ℝ ∞ (gradient Ψ) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hΨ.fderiv_right (m := ∞) (by simp))
  let B := linearizedConductivity p γ (gradient Ψ)
  have hB : CalderonN.SmoothMetric S B := by
    refine ⟨?_,?_⟩
    · intro i j
      exact LinearizedLocal.coefficient_contDiffOn S hS p γ (gradient Ψ)
        (hγSmooth.mono (fun x hx => hx.2.1)) hGradSmooth.contDiffOn
        (fun x hx => hNoncritical x hx.1) i j
    · intro x hx
      exact linearizedConductivity_posDef p hp γ (gradient Ψ) x hx.2.2
        (hNoncritical x hx.1)
  obtain ⟨V,A,c,hV,hKV,hVS,hA,hMatch,hc,hEll,hGraph,hData⟩ :=
    exists_global_smoothSPD_collar_boundary_data D K S hK hS hKS B hB
  have hVO : V⊆O := fun x hx => (hVS hx).1
  refine ⟨V,A,c,hV,hKV,hVO,hA,?_,hc,hEll,hGraph,hData⟩
  intro x hx
  rw [hMatch hx.2]
  ext i j
  change fluxDerivative p (γ x) (gradient Ψ x)
      (EuclideanSpace.single j (1 : ℝ)) i =
    fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i
  rw [hGradient ⟨hx.1,hVO hx.2⟩]

theorem exists_actual_global_linearized_tensor_near_entire_original_boundary
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (a : X → X) (Ψ : X → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (O : Set X) (hO : IsOpen O)
    (hFrontier : frontier (D.carrier : Set X)⊆O)
    (hNoncritical : ∀ x∈O,gradient Ψ x≠0)
    (hGradient : EqOn (gradient Ψ) a (closure (D.carrier : Set X)∩O)) :
    ∃ (V : Set X) (A : CalderonN.MetricField (m+1)) (c : ℝ),
      IsOpen V ∧ frontier (D.carrier : Set X)⊆V ∧ V⊆O ∧
      CalderonN.SmoothMetric univ A ∧
      EqOn A (linearizedConductivity p γ a)
        (closure (D.carrier : Set X)∩V) ∧
      0<c ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A x) c) ∧
      (∀ k : ℕ,SobolevSpace.Boundary.HasContDiffGraphBoundary k
        (D.carrier : Set X)) ∧
      ∀ (k : ℕ) (i j : Fin (m+1)),ContDiffUpToBoundary k
        (fun x => A x i j) (D.carrier : Set X) := by
  have hCompact : IsCompact (frontier (D.carrier : Set X)) :=
    D.bounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  exact exists_actual_global_linearized_tensor_near_compact_original_gradient
    D p hp γ hγ a Ψ hΨ O hO hNoncritical hGradient
      (frontier (D.carrier : Set X)) hCompact frontier_subset_closure hFrontier

end WeightedCalderon.ConductivityMetric
