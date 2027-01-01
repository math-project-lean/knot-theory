import P026TrivialityBlowdownDescent
import P026TrivialityClosedPaste

/-! Fill the literal removed original puncture with a constant projection.
The construction keeps the complete original shell unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable {K : Representative} (d : ImmersedDisk K)

abbrev OriginalFullBall := Metric.closedBall (0 : E4) 1

def originalPunctureClosed : Set E4 :=
  (punctureGeometry d).chart '' Metric.closedBall 0 (punctureGeometry d).radius

def shellPart : Set (OriginalFullBall) := {q | q.val ∈ PuncturedSpace d}
def puncturePart : Set (OriginalFullBall) := {q | q.val ∈ originalPunctureClosed d}

theorem shellPart_closed : IsClosed (shellPart d) := by
  have hc : IsCompact (PuncturedSpace d) := isCompact_iff_compactSpace.mpr inferInstance
  exact hc.isClosed.preimage continuous_subtype_val

theorem originalPunctureClosed_compact : IsCompact (originalPunctureClosed d) :=
  (isCompact_closedBall (0 : E4) (punctureGeometry d).radius).image
    (punctureGeometry d).smooth.continuous

theorem puncturePart_closed : IsClosed (puncturePart d) :=
  (originalPunctureClosed_compact d).isClosed.preimage continuous_subtype_val

theorem shell_puncture_cover : shellPart d ∪ puncturePart d = univ := by
  ext q
  simp only [mem_union, mem_univ, iff_true]
  by_cases h : q.val ∈ PuncturedSpace d
  · exact Or.inl h
  · right
    change q.val ∈ (punctureGeometry d).chart '' Metric.closedBall 0 (punctureGeometry d).radius
    have hp : q.val ∈ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius := by
      by_contra hn
      exact h ⟨q.property,hn⟩
    obtain ⟨u,hu,he⟩ := hp
    exact ⟨u, Metric.ball_subset_closedBall hu, he⟩

def originalShellToBall (q : PuncturedSpace d) : OriginalFullBall :=
  ⟨q.val,q.property.1⟩

def shellPartToOriginal : C(shellPart d, PuncturedSpace d) :=
  ⟨fun q => ⟨q.val.val,q.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

variable {Z : Type*} [TopologicalSpace Z]
variable (P : C(PuncturedSpace d,Z)) (c : Z)
  (hboundary : ∀ q : PuncturedSpace d, q.val ∈ originalPunctureClosed d → P q = c)

/-- The removed coordinate ball is filled, while the actual shell is read
back pointwise. Only equality on the true common boundary is needed. -/
def originalPunctureFill : C(OriginalFullBall,Z) :=
  closedPaste (shellPart d) (puncturePart d)
    (shellPart_closed d) (puncturePart_closed d) (shell_puncture_cover d)
    (P.comp (shellPartToOriginal d)) (ContinuousMap.const _ c)
    (fun q hs ht => hboundary ⟨q.val,hs⟩ ht)

@[simp] theorem originalPunctureFill_shell (q : PuncturedSpace d) :
    originalPunctureFill d P c hboundary (originalShellToBall d q) = P q := by
  exact closedPaste_left (shellPart d) (puncturePart d)
    (shellPart_closed d) (puncturePart_closed d) (shell_puncture_cover d)
    (P.comp (shellPartToOriginal d)) (ContinuousMap.const _ c)
    (fun q hs ht => hboundary ⟨q.val,hs⟩ ht)
    ⟨originalShellToBall d q,q.property⟩

@[simp] theorem originalPunctureFill_puncture (q : OriginalFullBall)
    (hq : q.val ∈ originalPunctureClosed d) :
    originalPunctureFill d P c hboundary q = c := by
  exact closedPaste_right (shellPart d) (puncturePart d)
    (shellPart_closed d) (puncturePart_closed d) (shell_puncture_cover d)
    (P.comp (shellPartToOriginal d)) (ContinuousMap.const _ c)
    (fun q hs ht => hboundary ⟨q.val,hs⟩ ht) ⟨q,hq⟩

/-- Any pointwise algebraic property of the original field and the fill
value is retained on the whole filled ball. -/
theorem originalPunctureFill_property (R : Z → Prop)
    (hP : ∀ q, R (P q)) (hc : R c) (q : OriginalFullBall) :
    R (originalPunctureFill d P c hboundary q) := by
  by_cases hq : q.val ∈ PuncturedSpace d
  · have hr := originalPunctureFill_shell d P c hboundary ⟨q.val,hq⟩
    change originalPunctureFill d P c hboundary q = P ⟨q.val,hq⟩ at hr
    rw [hr]
    exact hP _
  · have ht : q ∈ puncturePart d :=
      (show q ∈ shellPart d ∪ puncturePart d by rw [shell_puncture_cover]; trivial).resolve_left hq
    rw [originalPunctureFill_puncture d P c hboundary q ht]
    exact hc

#print axioms originalPunctureFill
#print axioms originalPunctureFill_property
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
