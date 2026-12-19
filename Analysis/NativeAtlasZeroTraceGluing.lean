module
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace.Reconstruction
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.BoundaryPiece.Assembly
public import HalfspaceHilbertTraceKernel
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Genuine finite-atlas gluing of native zero-boundary Sobolev pieces.
Every actual flattened atlas piece in the halfspace supported-test closure
returns to the physical supported-test closure. The actual scalar atlas
partition and compact interior cutoff recover the original native graph.
This works at every finite native ENNReal exponent, including literal 2,
without pretending ofReal 2 and 2 have definitionally equal graphs.
The source must still prove that its true localized tails meet these
flattened membership hypotheses; arbitrary local chart windows do not
silently become the full atlas cutoff pieces. No continuity is assumed.
Reuse: PDEAtlas Team Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, scalar ZeroTrace.Reconstruction and
BoundaryPiece.Assembly; scalar partition proof adapts the actual Banach-valued
private atlas_partition in Boundary.ZeroTrace.VectorValued.Trace.C1Converse.
New native scalar assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Extension.C1.BoundaryPiece
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem atlas_boundary_cutoff_mem_Wkp0_of_flatten {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : Boundary.C1ExtensionAtlas (m+1) Ω]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin hΩ.N) (U : WkpSpaceOn (m+1) 1 p Ω)
    (hflat : flattenCLM (p := p) i U ∈
      (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := HalfSpace.upper (m+1))).toSubmodule) :
    cutoffCLM (hΩ.boundaryCutoff i) U ∈
      (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := Ω)).toSubmodule := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let V := boundaryCLM (p := p) i U
  let R := restrictCLM hΩ.isOpen.measurableSet (subset_univ Ω) V
  have hmem := SobolevSpace.Trace.C1.restrict_boundaryFromUpperCLM_mem_Wkp0 hp i
    (flattenCLM (p := p) i U) hflat
  change R ∈ (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := Ω)).toSubmodule at hmem
  have he : R = cutoffCLM (hΩ.boundaryCutoff i) U := by
    apply WkpSpaceOn.ext_of_base_ae hΩ.isOpen
    filter_upwards [restrictCLM_apply_ae hΩ.isOpen.measurableSet (subset_univ Ω) V (baseIndex (m+1) 1),
      boundaryCLM_agree_ae (p := p) i U,cutoffCLM_base_apply_ae (hΩ.boundaryCutoff i) U] with x hr hb hc
    have hrr : baseRepresentative R x = baseRepresentative V x := hr
    have hbb : baseRepresentative V x = (hΩ.boundaryCutoff i).toFun x*baseRepresentative U x := hb
    have hcc : baseRepresentative (cutoffCLM (hΩ.boundaryCutoff i) U) x =
        (hΩ.boundaryCutoff i).toFun x*baseRepresentative U x := hc
    exact hrr.trans (hbb.trans hcc.symm)
  exact he ▸ hmem

 theorem atlas_partition_H1_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : Boundary.C1ExtensionAtlas (m+1) Ω]
    {p : ENNReal} [Fact (1 ≤ p)] (U : WkpSpaceOn (m+1) 1 p Ω) :
    cutoffCLM hΩ.interiorCutoff U+∑ i,cutoffCLM (hΩ.boundaryCutoff i) U = U := by
  classical
  let I := cutoffCLM hΩ.interiorCutoff U
  let B := fun i : Fin hΩ.N => cutoffCLM (hΩ.boundaryCutoff i) U
  apply WkpSpaceOn.ext_of_base_ae hΩ.isOpen
  have hi := cutoffCLM_base_apply_ae hΩ.interiorCutoff U
  have hb := ae_all_iff.mpr (fun i : Fin hΩ.N => cutoffCLM_base_apply_ae (hΩ.boundaryCutoff i) U)
  filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM I) (∑ i,wkpBaseCoordinateCLM (B i)),
    Lp.coeFn_finsetSum (Finset.univ : Finset (Fin hΩ.N)) (fun i => wkpBaseCoordinateCLM (B i)),
    hi,hb,ae_restrict_mem hΩ.isOpen.measurableSet] with x hadd hsum hix hbx hxΩ
  have hr : wkpBaseCoordinateCLM (I+∑ i,B i) =
      wkpBaseCoordinateCLM I+∑ i,wkpBaseCoordinateCLM (B i) := by simp only [map_add,map_sum]
  change wkpBaseCoordinateCLM (I+∑ i,B i) x = wkpBaseCoordinateCLM U x
  rw [hr,hadd,Pi.add_apply,hsum]
  simp only [Finset.sum_apply]
  have hI : wkpBaseCoordinateCLM I x = hΩ.interiorCutoff.toFun x*wkpBaseCoordinateCLM U x := hix
  have hB (i : Fin hΩ.N) : wkpBaseCoordinateCLM (B i) x =
      (hΩ.boundaryCutoff i).toFun x*wkpBaseCoordinateCLM U x := hbx i
  rw [hI,Finset.sum_congr rfl (fun i _ => hB i)]
  calc
    _ = (hΩ.interiorCutoff.toFun x+∑ i,(hΩ.boundaryCutoff i).toFun x)*wkpBaseCoordinateCLM U x := by
      rw [add_mul,Finset.sum_mul]
    _ = _ := by rw [hΩ.cutoff_sum_eq_one x hxΩ,one_mul]

 theorem mem_Wkp0_of_all_flatten_mem_Wkp0 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : Boundary.C1ExtensionAtlas (m+1) Ω]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (U : WkpSpaceOn (m+1) 1 p Ω)
    (hflat : ∀ i : Fin hΩ.N,flattenCLM (p := p) i U ∈
      (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := HalfSpace.upper (m+1))).toSubmodule) :
    U ∈ (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := Ω)).toSubmodule := by
  let Z := (wkp0SubmoduleOn (n := m+1) (k := 1) (p := p) (Ω := Ω)).toSubmodule
  rw [← atlas_partition_H1_eq U]
  apply Z.add_mem
  · exact SobolevSpace.Trace.C1.cutoffCLM_mem_Wkp0 hp hΩ.interiorCutoff hΩ.interiorCutoff_support U
  · apply Z.sum_mem
    intro i _
    exact atlas_boundary_cutoff_mem_Wkp0_of_flatten hp i U (hflat i)

end WeightedCalderon.Extension
