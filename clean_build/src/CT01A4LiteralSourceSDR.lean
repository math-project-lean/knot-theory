import CT01PostedSourceRetainedSDR
import CT01OriginalSigmaEulerRetained
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01A4LiteralSourceSDR
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031045V2 GP031047 GP031050
open CT01PostedSourceRetainedSDR CT01ActualSourceRetainedClockSDR
open CT01CurrentSurfaceCompactCoverPullback
open CT01OriginalRetainedSignedSuppliers
open Geometry.GP03.OriginalEulerCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "A" => PuncturedSource d.disk
local notation "Y" => OriginalSigma x d G
local notation "Ret" => ct01ActualRetained x d G

/-- The literal included original A of frozen A4, not the collared cut model. -/
def originalAIntoRetainedOpen : C(A,↥Ret) := by
  let E := sourceRetainedOpenHomeo x d G
  exact (⟨E,E.continuous⟩ : C(originalSurfacePortion x d G,↥Ret)).comp (exactCT08CoreLift x d G)

def originalAIntoSameCompactCut (t : T) : C(A,↥(ct01SourceRetainedCompact x d G t)) := by
  let f := exactCT08CoreLift x d G
  have inside (p : A) : (f p).val ∈ sourceClosedAtSameAmbientClock x d t := by
    change (0:ℝ) ≤ 2+t.val
    linarith [t.property.1]
  let n : C(A,↥(sourceClosedAtSameAmbientClock x d t)) :=
    ⟨fun p => ⟨(f p).val,inside p⟩,(continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let E := sourceRetainedCompactHomeo x d G t
  exact (⟨E,E.continuous⟩ : C(↥(sourceClosedAtSameAmbientClock x d t),↥(ct01SourceRetainedCompact x d G t))).comp n

/-- The source inclusion of A really is the literal original core posting,
and factors through the actual retained compact cut for EVERY supplied t. -/
theorem original_A_same_cut_literal_inclusion_square (t : T) :
    (actual_source_posted_retained_core_inclusion x d G t).comp
      (originalAIntoSameCompactCut x d G t) = originalAIntoRetainedOpen x d G ∧
    ∀ p, (originalAIntoRetainedOpen x d G p).val =
      retainedInDivisor x d G (exactCT08CoreLift x d G p) := by
  refine ⟨?_,fun _ => rfl⟩
  ext p
  rfl

/-- The actual open retained source retracts to the ORIGINAL A with its
literal core inclusion, not merely to a separate homeomorphic model. -/
theorem actual_source_retained_strong_retracts_to_original_A :
    let j := originalAIntoRetainedOpen x d G
    ∃ (r : C(↥Ret,A)) (H : C(unitInterval × ↥Ret,↥Ret)),
      Function.LeftInverse r j ∧ (∀ p,H (0,p) = p) ∧
      (∀ p,H (1,p) = j (r p)) ∧ (∀ u p,H (u,j p) = j p) := by
  let E := sourceRetainedOpenHomeo x d G
  let i := exactCT08CoreLift x d G
  let r₀ := actual_CT08_retained_source_retraction x d G
  let H₀ := actual_CT08_retained_scale_deformation x d G
  let rev : C(unitInterval,unitInterval) :=
    ⟨fun u => ⟨1-u.val,sub_nonneg.mpr u.property.2,by linarith [u.property.1]⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
  have rev0 : rev 0 = 1 := by ext; change 1-(0:ℝ)=1; ring
  have rev1 : rev 1 = 0 := by ext; change 1-(1:ℝ)=0; ring
  let r : C(↥Ret,A) := r₀.comp ⟨E.symm,E.symm.continuous⟩
  let H : C(unitInterval × ↥Ret,↥Ret) :=
    ⟨fun p => E (H₀ (E.symm p.2,rev p.1)),E.continuous.comp
      (H₀.continuous.comp ((E.symm.continuous.comp continuous_snd).prodMk
        (rev.continuous.comp continuous_fst)))⟩
  have lr (p : A) : r₀ (i p) = p := rfl
  have fixed (u : unitInterval) (p : A) : H₀ (i p,u) = i p := by
    apply Subtype.ext
    rfl
  refine ⟨r,H,?_,?_,?_,?_⟩
  · intro p
    change r₀ (E.symm (E (i p))) = p
    rw [E.symm_apply_apply,lr]
  · intro p
    change E (H₀ (E.symm p,rev 0)) = p
    rw [rev0]
    exact (congrArg E (actual_CT08_retained_scale_one x d G (E.symm p))).trans (E.apply_symm_apply p)
  · intro p
    change E (H₀ (E.symm p,rev 1)) = E (i (r₀ (E.symm p)))
    rw [rev1]
    apply congrArg E
    exact Subtype.ext (actual_CT08_retained_scale_zero x d G (E.symm p))
  · intro u p
    change E (H₀ (E.symm (E (i p)),rev u)) = E (i p)
    rw [E.symm_apply_apply,fixed]

#print axioms original_A_same_cut_literal_inclusion_square
#print axioms actual_source_retained_strong_retracts_to_original_A
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01A4LiteralSourceSDR
