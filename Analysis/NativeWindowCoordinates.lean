module

public import NativeProductFluxChain
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Genuine native H1 position coordinates for a compact chart window.
The actual field y -> chi(y)*y is constructed from genuine scalar smooth
compact graph constructors. Its EVERY weak coordinate is identified with
the literal classical coordinate derivative. On any actual open core
where chi=1, its base is y and its true first weak rows are the standard
basis vectors, on one common AE set. Thus joint geometry/state calculus
does not assume that the unbounded identity coordinate map is in L2.
Reuse pinned Apache-2.0 PDEAtlas smooth graph construction, finite vector
reconstruction and total partial/Frechet derivative compatibility;
Mathlib genuine equality-of-germs derivative theorem. New assembly
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

def nativeWindowCoordinates {n : ℕ} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    W^{1,2}(D; EuclideanSpace ℝ (Fin n)) :=
  VectorValued.ofComponentsCLM (fun i : Fin n =>
    mkWkpSpaceOnOfContDiff (k := 1) (p := 2) (Ω := D)
      (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i)
      (χ.contDiff.smul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
      χ.hasCompactSupport.smul_right)

theorem nativeWindowCoordinates_coordinate_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (a : DerivIndex n 1) :
    ((nativeWindowCoordinates D χ).val a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x => WithLp.toLp 2 (fun i : Fin n =>
        PDE.iteratedPartialDeriv a.toList (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i) x) := by
  let Q : Fin n → WkpSpaceOn n 1 2 D := fun i =>
    mkWkpSpaceOnOfContDiff (k := 1) (p := 2) (Ω := D)
      (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i)
      (χ.contDiff.smul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
      χ.hasCompactSupport.smul_right
  have hQ (i : Fin n) :
      (wkpCoordinateCLM a (Q i) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n D] fun x =>
          PDE.iteratedPartialDeriv a.toList (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i) x :=
    mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := 2) (Ω := D)
      (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i)
      (χ.contDiff.smul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
      χ.hasCompactSupport.smul_right a
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae Q a,ae_all_iff.mpr hQ]
    with x hx hqx
  change (VectorValued.ofComponentsCLM Q).val a x=_
  rw [hx]
  exact PiLp.ext (fun i => hqx i)

theorem nativeWindowCoordinates_base_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    ((nativeWindowCoordinates D χ).val (baseIndex n 1) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x => χ x • x := by
  filter_upwards [nativeWindowCoordinates_coordinate_ae D χ (baseIndex n 1)] with x hx
  rw [hx]
  apply PiLp.ext
  intro i
  simp only [baseIndex_toList,PDE.iteratedPartialDeriv,PiLp.smul_apply]

theorem nativeWindowCoordinates_actual_core_rows {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hχ : EqOn (fun x => χ x) (fun _ => 1) U) :
    ∀ᵐ x ∂domainMeasure n D,x ∈ U →
      (nativeWindowCoordinates D χ).val (baseIndex n 1) x=x ∧
      ∀ k : Fin n,(nativeWindowCoordinates D χ).val (singleDerivIndex n k) x=
        EuclideanSpace.single k (1 : ℝ) := by
  filter_upwards [nativeWindowCoordinates_base_ae D χ,
    ae_all_iff.mpr (fun k : Fin n => nativeWindowCoordinates_coordinate_ae D χ (singleDerivIndex n k))]
    with x hb hd hxU
  refine ⟨?_,?_⟩
  · have hχx : χ x=1 := hχ hxU
    rw [hb,hχx,one_smul]
  · intro k
    rw [hd k]
    apply PiLp.ext
    intro i
    have hEq : (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i)
        =ᶠ[𝓝 x] (fun y => y i) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      simp only [hχ hy,one_smul]
    have hproj : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => y i) x=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.fderiv
    simp only [singleDerivIndex_toList]
    change PDE.iteratedPartialDeriv [k] (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i) x=
      (EuclideanSpace.single k (1 : ℝ)) i
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => χ y • y i) x
      (EuclideanSpace.single k (1 : ℝ))=_
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.single k (1 : ℝ))) (hEq.fderiv_eq.trans hproj)

end WeightedCalderon.CriticalRegularity
