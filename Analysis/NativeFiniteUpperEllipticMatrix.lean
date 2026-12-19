module
public import RelativeUpperEllipticMatrix
public import PDE.Spaces.Sobolev.Calculus.Composition.Reciprocal
public import ActualLocalLinearH2
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual finite native matrix realization. The full Wk-infinity graph and
global Lipschitz constants are constructed from genuine Ck compact
perturbations; native coercivity follows from the actual pointwise quadratic
law on the open upper halfspace. No native coefficient/budget certificate
is supplied. Codex AI; PDEAtlas Team Apache-2.0 native graph constructors
and compact-perturbation derivative integrability, and Mathlib's compact
C1 Lipschitz theorem are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Approximation PDE
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_native_finite_upper_elliptic_matrix
    {k : ℕ} (hk : 0<k)
    (g : Fin n→Fin n→ℝ^n→ℝ)
    (hg : ∀ i j,ContDiff ℝ k (g i j))
    (b : Fin n→Fin n→ℝ)
    (hCompact : ∀ i j,HasCompactSupport (fun x => g i j x-b i j))
    {c : ℝ} (hc : 0<c)
    (hLower : ∀ x∈HalfSpace.upper n,∀ ξ : Fin n→ℝ,
      c*∑ i,(ξ i)^2≤∑ i,∑ j,g i j x*ξ j*ξ i) :
    ∃ (A : Fin n→Fin n→W^{k,∞}(HalfSpace.upper n))
      (C : Fin n→Fin n→NNReal),
      (∀ i j,LipschitzWith (C i j) (g i j)) ∧
      (∀ i j (α : DerivIndex n k),
        (wkpCoordinateCLM α (A i j) : ℝ^n→ℝ)
          =ᵐ[domainMeasure n (HalfSpace.upper n)]
            fun x => iteratedPartialDeriv (n := n) α.toList (g i j) x) ∧
      (∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] g i j) ∧
      AEUniformlyElliptic
        (fun i j => wkpBaseCoordinateCLM (A i j)) c := by
  classical
  have hMem (i j : Fin n) (α : DerivIndex n k) :=
    memLp_top_iteratedPartialDeriv_of_contDiff_sub_const
      (g i j) (b i j) (hg i j) (hCompact i j) (HalfSpace.upper n) α
  let A : Fin n→Fin n→W^{k,∞}(HalfSpace.upper n) := fun i j =>
    mkWkpSpaceOnOfContDiffMemLpFinite
      (n := n) (k := k) (p := (∞ : ENNReal)) (Ω := HalfSpace.upper n)
      (g i j) (hg i j) (hMem i j)
  have hRead (i j : Fin n) (α : DerivIndex n k) :
      (wkpCoordinateCLM α (A i j) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun x => iteratedPartialDeriv (n := n) α.toList (g i j) x := by
    simpa [A] using
      mkWkpSpaceOnOfContDiffMemLpFinite_apply_ae
        (n := n) (k := k) (p := (∞ : ENNReal)) (Ω := HalfSpace.upper n)
        (g i j) (hg i j) (hMem i j) α
  have hBase (i j : Fin n) :
      (wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] g i j := by
    simpa [baseIndex_toList,iteratedPartialDeriv] using hRead i j (baseIndex n k)
  have hLip (i j : Fin n) : ∃ C : NNReal,LipschitzWith C (g i j) := by
    have hne : (k : WithTop ℕ∞)≠0 := by exact_mod_cast hk.ne'
    obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (hCompact i j) ((hg i j).sub contDiff_const) hne
    refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa only [dist_sub_right] using hC.dist_le_mul x y
  choose C hC using hLip
  refine ⟨A,C,hC,hRead,hBase,hc,?_⟩
  have hAll : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ) x=g i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hBase i j
  filter_upwards [hAll,ae_restrict_mem (HalfSpace.isOpen_upper (n := n)).measurableSet]
    with x hx hxu
  intro ξ
  simpa only [hx,pow_two] using hLower x hxu ξ

end WeightedCalderon.CriticalRegularity
