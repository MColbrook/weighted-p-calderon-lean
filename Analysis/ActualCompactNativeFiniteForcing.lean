module
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.FDeriv.Calculus
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Actual compact finite-order forcing graphs, with every classical derivative
row recorded. Compact support gives genuine L2 membership even on an unbounded
halfspace. A true smooth cutoff constructs the local model before any native
graph is used. No regularity or graph certificate for the original L2 force
is assumed. Reuses PDEAtlas Team (Apache-2.0) finite classical-to-weak
constructors and Mathlib smooth cutoffs. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open PDE
open scoped ContDiff ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n k : ℕ} {Ω : Set (ℝ^n)}

theorem exists_actual_compact_native_finite_forcing
    (f : ℝ^n → ℝ) (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ∃ U : W^{k,2}(Ω),
      (∀ α : DerivIndex n k,
        (wkpCoordinateCLM α U : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
          fun x => iteratedPartialDeriv (n := n) α.toList f x) ∧
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] f := by
  have hMem (α : DerivIndex n k) :
      MemLp (fun x => iteratedPartialDeriv (n := n) α.toList f x)
        2 (domainMeasure n Ω) :=
    (PDE.contDiff_iteratedPartialDeriv_of_le (n := n) hf α.toList
      α.toList_length_le).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_iteratedPartialDeriv (n := n) hfc α.toList)
  let U : W^{k,2}(Ω) :=
    mkWkpSpaceOnOfContDiffMemLpFinite
      (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) f hf hMem
  have hRead (α : DerivIndex n k) :
      (wkpCoordinateCLM α U : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => iteratedPartialDeriv (n := n) α.toList f x := by
    simpa [U] using
      mkWkpSpaceOnOfContDiffMemLpFinite_apply_ae
        (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) f hf hMem α
  refine ⟨U,hRead,?_⟩
  simpa [baseIndex_toList,iteratedPartialDeriv] using hRead (baseIndex n k)

theorem exists_actual_local_native_finite_forcing
    (f : ℝ^n → ℝ) (hf : ContDiff ℝ k f)
    (K O : Set (ℝ^n)) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (V : Set (ℝ^n)) (q : ℝ^n → ℝ) (U : W^{k,2}(Ω)),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      ContDiff ℝ k q ∧ HasCompactSupport q ∧ tsupport q ⊆ O ∧
      EqOn q f V ∧
      (∀ α : DerivIndex n k,
        (wkpCoordinateCLM α U : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
          fun x => iteratedPartialDeriv (n := n) α.toList q x) ∧
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] q := by
  obtain ⟨W,hW,hKW,hWO,hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨V,hV,hKV,hVW,_⟩ :=
    exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW isClosed_closure hVW
  let q : ℝ^n → ℝ := fun x => χ x * f x
  have hqSupp : Function.support q ⊆ W := by
    intro x hx
    rw [←hSupp]
    change χ x ≠ 0
    intro hz
    exact hx (by simp only [q,hz,zero_mul])
  have hqc : HasCompactSupport q :=
    hWc.of_isClosed_subset (isClosed_tsupport _) (closure_mono hqSupp)
  have hq : ContDiff ℝ k q := (hχ.of_le (by simp)).mul hf
  have hqO : tsupport q ⊆ O := by
    exact (closure_mono hqSupp).trans hWO
  have hEq : EqOn q f V := by
    intro x hx
    change χ x * f x=f x
    rw [(hOne x).mp (subset_closure hx),one_mul]
  obtain ⟨U,hRead,hBase⟩ :=
    exists_actual_compact_native_finite_forcing (Ω := Ω) q hq hqc
  exact ⟨V,q,U,hV,hKV,(fun x hx => hWO (subset_closure (hVW (subset_closure hx)))),
    hq,hqc,hqO,hEq,hRead,hBase⟩

end WeightedCalderon.CriticalRegularity
