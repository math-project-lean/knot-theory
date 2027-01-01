import KnotHolonomy.ContractRevision20261109.SourceHalfOpenHomotopyLift
import KnotHolonomy.ContractRevision20261109.SourceCapFilledAxisLimit

/-!
The actual cap-cover caller for terminal-collapse lifting. These are data of a
continuous base homotopy, to be supplied by the actual curtain neighborhood.
The covering and half-open lift are constructed internally on the SAME original
cyclic cover; no lifting function or endpoint continuity is supplied as an input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SC30OwnedTerminalLiftData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapIntrinsicCollar
open SourceHalfOpenHomotopyLift
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

structure TerminalData (A : Type*) [TopologicalSpace A] where
  initial : C(A,CapFilledCarrier x d n)
  base : C(unitInterval×A,ClosedBall4)
  zero : ∀a,base (0,a)=capBranchedProjection x d n (initial a)
  complement : ∀(t : unitInterval) a,t.val<1 →
    initial a∈range (capCoverInclusion x d n) → (base (t,a)).val∉sourceCapDivisor x d
  axis_fixed : ∀t a p,initial a=capBranchInclusion x d n p →
    base (t,a)=capAxisPointInBall x d p
  terminal : ∀a,(base (1,a)).val∈sourceCapDivisor x d

variable {A : Type*} [TopologicalSpace A] (D : TerminalData x d n A)

def initialCoverLocus : Set A := D.initial ⁻¹' range (capCoverInclusion x d n)

theorem initialCoverLocus_isOpen : IsOpen (initialCoverLocus x d n D) :=
  (capCoverInclusion_range_isOpen x d n).preimage D.initial.continuous

def initialCoverReadback : C(initialCoverLocus x d n D,CapCyclicComplementCover x d n) where
  toFun a := (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.toHomeomorph.symm
    ⟨D.initial a.val,a.property⟩
  continuous_toFun :=
    (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.toHomeomorph.symm.continuous.comp
      ((D.initial.continuous.comp continuous_subtype_val).subtype_mk _)

theorem initialCoverReadback_inclusion (a : initialCoverLocus x d n D) :
    capCoverInclusion x d n (initialCoverReadback x d n D a)=D.initial a.val :=
  congrArg Subtype.val
    ((capCoverInclusion_isOpenEmbedding x d n).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨D.initial a.val,a.property⟩)

def openTimeInclude (t : OpenTime) : unitInterval := ⟨t.val,t.property.1,t.property.2.le⟩

theorem openTimeInclude_continuous : Continuous openTimeInclude :=
  continuous_subtype_val.subtype_mk _

@[simp] theorem openTimeInclude_zero : openTimeInclude openTimeZero=0 := rfl

def terminalComplementHomotopy : C(OpenTime×initialCoverLocus x d n D,SourceCapComplement x d) where
  toFun q := ⟨D.base (openTimeInclude q.1,q.2.val),
    D.complement (openTimeInclude q.1) q.2.val q.1.property.2 q.2.property⟩
  continuous_toFun := (D.base.continuous.comp
    ((openTimeInclude_continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem terminalComplementHomotopy_zero (a : initialCoverLocus x d n D) :
    terminalComplementHomotopy x d n D (openTimeZero,a)=
      capCyclicCoverProjection x d n (initialCoverReadback x d n D a) := by
  apply Subtype.ext
  change D.base (0,a.val)=(capCyclicCoverProjection x d n (initialCoverReadback x d n D a)).val
  rw [D.zero,←initialCoverReadback_inclusion x d n D a]
  rfl

def terminalComplementLift : C(OpenTime×initialCoverLocus x d n D,CapCyclicComplementCover x d n) :=
  halfOpenLift (capCyclicCoverProjection_isCovering x d n)
    (terminalComplementHomotopy x d n D) (initialCoverReadback x d n D)
    (terminalComplementHomotopy_zero x d n D)

theorem terminalComplementLift_projection (q : OpenTime×initialCoverLocus x d n D) :
    (capCyclicCoverProjection x d n (terminalComplementLift x d n D q)).val=
      D.base (openTimeInclude q.1,q.2.val) :=
  congrArg Subtype.val (halfOpenLift_projection (capCyclicCoverProjection_isCovering x d n)
    (terminalComplementHomotopy x d n D) (initialCoverReadback x d n D)
    (terminalComplementHomotopy_zero x d n D) q)

theorem terminalComplementLift_zero (a : initialCoverLocus x d n D) :
    terminalComplementLift x d n D (openTimeZero,a)=initialCoverReadback x d n D a :=
  halfOpenLift_zero (capCyclicCoverProjection_isCovering x d n)
    (terminalComplementHomotopy x d n D) (initialCoverReadback x d n D)
    (terminalComplementHomotopy_zero x d n D) a

def terminalAxisParameter (a : A) : CapSurface x :=
  (capParameterCoordinates x d).symm ⟨(D.base (1,a)).val,D.terminal a⟩

theorem terminalAxisParameter_projection (a : A) :
    capAxisPointInBall x d (terminalAxisParameter x d n D a)=D.base (1,a) := by
  apply Subtype.ext
  change (sourceCap x d).map (terminalAxisParameter x d n D a)=(D.base (1,a)).val
  exact congrArg (fun z : sourceCapDivisor x d => z.val) ((capParameterCoordinates x d).apply_symm_apply
    ⟨(D.base (1,a)).val,D.terminal a⟩)

theorem terminalAxisParameter_continuous : Continuous (terminalAxisParameter x d n D) :=
  (capParameterCoordinates x d).symm.continuous.comp
    ((continuous_subtype_val.comp (D.base.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _)

#print axioms terminalComplementLift
#print axioms terminalAxisParameter_continuous
end KnotHolonomy.ContractRevision20261109.SC30OwnedTerminalLiftData
