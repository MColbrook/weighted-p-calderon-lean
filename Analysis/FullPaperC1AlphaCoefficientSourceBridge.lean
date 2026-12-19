module
public import production_contract_full.BoundaryHolderTopology
public import FullPaperWeakDNSourceBridge
public import SmoothClosedC1AlphaCoefficient
/-! Exact full C1,alpha coefficient norm/topology bridge.
The generated pure norm-ball topology is the actual metric sum topology,
including value, true gradient and full Holder seminorm. No higher jets
or stronger compactness hypothesis is introduced. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set TopologicalSpace WeightedCalderon.CriticalRegularity
open scoped NNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def closedC1JetSourceEquiv {n : ℕ} (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    ClosedC1Jet D a ≃ ClosedHolderFirstJet
      (S := closure (D.carrier : Set (Space n))) (E := Space n) a where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl

theorem closedC1JetDistance_eq_source {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (f g : ClosedC1Jet D a) :
    closedC1JetDistance D a f g=
      dist (closedC1JetSourceEquiv D a f) (closedC1JetSourceEquiv D a g) := rfl

def closedC1JetSourceHomeomorph {n : ℕ} (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    ClosedC1Jet D a ≃ₜ ClosedHolderFirstJet
      (S := closure (D.carrier : Set (Space n))) (E := Space n) a where
  toEquiv := closedC1JetSourceEquiv D a
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨r,hr,hsub⟩ :=
      Metric.isOpen_iff.mp hU (closedC1JetSourceEquiv D a x) hx
    refine ⟨{g | closedC1JetDistance D a x g<r},?_,?_,?_⟩
    · intro g hg
      apply hsub
      change dist (closedC1JetSourceEquiv D a g) (closedC1JetSourceEquiv D a x)<r
      rw [dist_comm,←closedC1JetDistance_eq_source]
      exact hg
    · exact isOpen_generateFrom_of_mem ⟨x,r,hr,rfl⟩
    · change closedC1JetDistance D a x x<r
      rw [closedC1JetDistance_eq_source,dist_self]
      exact hr
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro U ⟨x,r,hr,rfl⟩
    change IsOpen {g : ClosedHolderFirstJet
      (S := closure (D.carrier : Set (Space n))) (E := Space n) a |
        closedC1JetDistance D a x ((closedC1JetSourceEquiv D a).symm g)<r}
    have he : {g : ClosedHolderFirstJet
        (S := closure (D.carrier : Set (Space n))) (E := Space n) a |
          closedC1JetDistance D a x ((closedC1JetSourceEquiv D a).symm g)<r}=
        Metric.ball (closedC1JetSourceEquiv D a x) r := by
      ext g
      change closedC1JetDistance D a x ((closedC1JetSourceEquiv D a).symm g)<r ↔
        dist g (closedC1JetSourceEquiv D a x)<r
      rw [closedC1JetDistance_eq_source]
      simp only [Equiv.apply_symm_apply,Metric.mem_ball,dist_comm]
    rw [he]
    exact Metric.isOpen_ball

theorem closedC1JetSourceHomeomorph_distance {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (u v : ClosedC1Jet D a) :
    dist (closedC1JetSourceHomeomorph D a u) (closedC1JetSourceHomeomorph D a v)=
      closedC1JetDistance D a u v := rfl

theorem closedC1JetSourceHomeomorph_norm {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (u : ClosedC1Jet D a) :
    closedHolderFirstJetNorm (closedC1JetSourceHomeomorph D a u)=
      closedC1JetNorm D a u := rfl

def smoothC1AlphaWeightSourceHomeomorph {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    SmoothC1AlphaWeight D a ≃ₜ
      WeightedCalderon.CriticalRegularity.SmoothClosedC1AlphaWeight (toSourceDomain D) a where
  toFun w := ⟨closedC1JetSourceHomeomorph D a w.1,w.2⟩
  invFun w := ⟨(closedC1JetSourceHomeomorph D a).symm w.1,w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((closedC1JetSourceHomeomorph D a).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((closedC1JetSourceHomeomorph D a).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem smoothC1AlphaWeightSourceHomeomorph_value {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (w : SmoothC1AlphaWeight D a) :
    (smoothC1AlphaWeightSourceHomeomorph D a w).1.1.1=w.1.1.1 := rfl

theorem smoothC1AlphaWeightSourceHomeomorph_gradient {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (w : SmoothC1AlphaWeight D a) :
    (smoothC1AlphaWeightSourceHomeomorph D a w).1.1.2=w.1.1.2 := rfl

theorem smoothC1AlphaWeightSourceHomeomorph_representative {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (w : SmoothC1AlphaWeight D a) :
    smoothClosedC1AlphaWeightRepresentative (smoothC1AlphaWeightSourceHomeomorph D a w)=
      smoothC1AlphaWeightRepresentative w := rfl

theorem smoothC1AlphaWeightSourceHomeomorph_isCompact_iff {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (K : Set (SmoothC1AlphaWeight D a)) :
    IsCompact ((smoothC1AlphaWeightSourceHomeomorph D a) '' K) ↔ IsCompact K :=
  (smoothC1AlphaWeightSourceHomeomorph D a).isCompact_image

end PalomarPaper
