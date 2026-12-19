module
public import PDE.Elliptic.Regularity.HigherOrder.UpperRegularityHigher
public import PDE.Elliptic.Regularity.HigherOrder.BoundaryHigher
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Genuine all-order tangent H10 graphs for the flat Dirichlet bootstrap.
Repeated true tangential trace theorems preserve H10; the native proved
higher-order weak regularity theorem CONSTRUCTS the Sobolev graph from the
original equation. No higher regularity of the unknown is assumed there.
This is a supporting graph endpoint, not the Schauder conclusion.
Codex AI; PDEAtlas Team Apache-2.0 higher-order
boundary and derivative-word proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem native_tangential_derivative_word_mem_H10
    {k : ℕ} (U : W^{k+1,2}(HalfSpace.upper n))
    (htrace : lowerOrderCLM (n := n) (k := 1) (m := k+1) (p := 2)
      (Ω := HalfSpace.upper n) (by omega) U∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (w : List (Fin n)) (hlen : w.length+1≤k+1)
    (htan : ∀ i∈w,i≠PDE.Common.lastIndex (n := n)) :
    derivativeWordCLM (n := n) (m := k+1) (r := 1) (p := 2)
      (Ω := HalfSpace.upper n) w hlen U∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  induction w generalizing k with
  | nil =>
    rw [derivativeWordCLM_nil_apply]
    exact htrace
  | cons i w ih =>
    cases k with
    | zero =>
      simp only [List.length_cons] at hlen
      omega
    | succ q =>
      let W : W^{q+1,2}(HalfSpace.upper n) :=
        derivativeWordCLM (n := n) (m := q+2) (r := q+1) (p := 2)
          (Ω := HalfSpace.upper n) [i] (by simp only [List.length_singleton]; omega) U
      have hW : lowerOrderCLM (n := n) (k := 1) (m := q+1) (p := 2)
          (Ω := HalfSpace.upper n) (by omega) W∈
            (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
        dsimp only [W]
        rw [lowerOrderCLM_derivativeWordCLM_apply]
        exact tangentialDerivativeWord_mem_H10_upper (r := q) U htrace i
          (htan i (by simp))
      have hlenW : w.length+1≤q+1 := by
        simp only [List.length_cons] at hlen
        omega
      have hRes := ih W hW hlenW (fun j hj => htan j (by simp only [List.mem_cons]; exact Or.inr hj))
      have hComp : derivativeWordCLM (n := n) (m := q+1) (r := 1) (p := 2)
          (Ω := HalfSpace.upper n) w hlenW W=
          derivativeWordCLM (n := n) (m := q+2) (r := 1) (p := 2)
            (Ω := HalfSpace.upper n) (i::w) hlen U := by
        simpa only [W,List.singleton_append] using
          derivativeWordCLM_comp (n := n) (m := q+2) (r := 1) (p := 2)
            (Ω := HalfSpace.upper n) [i] (by simp only [List.length_singleton]; omega) w hlenW
              (by simpa only [List.singleton_append] using hlen) U
      rwa [hComp] at hRes

theorem exists_native_upper_higher_graph_and_tangential_H10
    (k : ℕ)
    (A : Fin n → Fin n →
      W^{k + 1,∞}(HalfSpace.upper n))
    (a : Fin n → Fin n → ℝ^n → ℝ)
    (C : Fin n → Fin n → NNReal)
    (haLip : ∀ i j, LipschitzWith (C i j) (a i j))
    (haRep : ∀ i j,
      ⇑((A i j : WkpAmbientOn n (k + 1) ∞ (HalfSpace.upper n))
          (baseIndex n (k + 1)) :
            DerivLp n ∞ (HalfSpace.upper n))
        =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    {alpha : ℝ}
    (hA : AEUniformlyElliptic
      (n := n) (Ω := HalfSpace.upper n)
      (fun i j ↦
        ((A i j : WkpAmbientOn n (k + 1) ∞ (HalfSpace.upper n))
          (baseIndex n (k + 1)) :
            DerivLp n ∞ (HalfSpace.upper n)))
      alpha)
    (hnormal : 2 ≤ k → NormalCoefficientCompactPerturbation k A)
    (F : W^{k,2}(HalfSpace.upper n))
    (u : H¹₀(HalfSpace.upper n))
    (hu : IsWeakDivergenceSolution
      (n := n) (Ω := HalfSpace.upper n)
      (fun i j ↦
        ((A i j : WkpAmbientOn n (k + 1) ∞ (HalfSpace.upper n))
          (baseIndex n (k + 1)) :
            DerivLp n ∞ (HalfSpace.upper n)))
      ((F : WkpAmbientOn n k 2 (HalfSpace.upper n))
        (baseIndex n k) : DerivLp n 2 (HalfSpace.upper n))
      u) :
    ∃ W : W^{k+2,2}(HalfSpace.upper n),
      baseRepresentative W =ᵐ[domainMeasure n (HalfSpace.upper n)]
        (fun x => wkpBaseCoordinateCLM (u : H¹(HalfSpace.upper n)) x) ∧
      ∀ (w : List (Fin n)) (hlen : w.length+1≤k+2),
        (∀ i∈w,i≠PDE.Common.lastIndex (n := n)) →
        derivativeWordCLM (n := n) (m := k+2) (r := 1) (p := 2)
          (Ω := HalfSpace.upper n) w hlen W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  obtain ⟨W,hW⟩ := exists_principal_higherOrder_on_upper
    k A a C haLip haRep hA hnormal F u hu
  have hBase : lowerOrderCLM (n := n) (k := 1) (m := k+2) (p := 2)
      (Ω := HalfSpace.upper n) (by omega) W=(u : H¹(HalfSpace.upper n)) := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (n := n))
    simpa [baseRepresentative] using hW
  refine ⟨W,hW,?_⟩
  intro w hlen htan
  apply native_tangential_derivative_word_mem_H10 W ?_ w hlen htan
  rw [hBase]
  exact u.property

end WeightedCalderon.CriticalRegularity
