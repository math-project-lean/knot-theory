import P015OutgoingNativeCertificate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open GG01 GG02 GG25Canonical GC03

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)} {hn : 0 < n}
  {g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn g β p a)

def outgoingOriginalWindowProduct (q : axisBox a N.radius) : OutgoingProductCollar x d n :=
  (outgoingFullProductHomeomorph x d n hn).symm (N.L q)

theorem outgoingOriginalWindowProduct_cap (q : axisBox a N.radius) :
    (outgoingFullCapHomeomorph x d n hn (outgoingOriginalWindowProduct N q)).val = (N.L q).val.2 := by
  change (outgoingGraphCapHomeomorph x d n
    (outgoingFullProductHomeomorph x d n hn ((outgoingFullProductHomeomorph x d n hn).symm (N.L q)))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem outgoingOriginalWindowProduct_clock (q : axisBox a N.radius) :
    (outgoingOriginalWindowProduct N q).2 = (N.L q).val.1.2 :=
  congrArg Prod.snd (outgoingFullProductHomeomorph_inverse_parameter x d n hn (N.L q))

theorem outgoingOriginalWindowProduct_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingOriginalWindowProduct N) := by
  let F := fun z : OutgoingProductCollar x d n => (outgoingFullCapHomeomorph x d n hn z).val
  have hF : Topology.IsOpenEmbedding F :=
    (outgoingFilledCapCollarOpen x d n).isOpen.isOpenEmbedding_subtypeVal.comp
      (outgoingFullCapHomeomorph x d n hn).isOpenEmbedding
  apply Topology.IsOpenEmbedding.of_comp (outgoingOriginalWindowProduct N) hF
  have he : F ∘ outgoingOriginalWindowProduct N = (fun q => (N.L q).val.2) :=
    funext (outgoingOriginalWindowProduct_cap N)
  rw [he]
  exact N.embedding

def outgoingOriginalWindowClock (q : axisBox a N.radius) : ℝ := (N.L q).val.1.2.val

theorem outgoingOriginalWindowClock_continuous : Continuous (outgoingOriginalWindowClock N) := by
  unfold outgoingOriginalWindowClock
  fun_prop

/-- The original full D5 clock is open, through its actual full native product graph. -/
theorem outgoingOriginalWindowClock_isOpenMap : IsOpenMap (outgoingOriginalWindowClock N) := by
  have hp : IsOpenMap (fun z : OutgoingProductCollar x d n => z.2.val) :=
    (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp isOpenMap_snd
  have h := hp.comp (outgoingOriginalWindowProduct_isOpenEmbedding N).isOpenMap
  have he : (fun z : OutgoingProductCollar x d n => z.2.val) ∘ outgoingOriginalWindowProduct N =
      outgoingOriginalWindowClock N := by
    funext q
    exact congrArg Subtype.val (outgoingOriginalWindowProduct_clock N q)
  rwa [he] at h

theorem outgoingOriginalWindowClock_regular_lt (q : axisBox a N.radius) (hq : q.2.val ≠ 0) :
    outgoingOriginalWindowClock N q < β := by
  let q' : punctBox (a := a) (R := N.radius) :=
    (q.1,⟨q.2.val,by
      exact ⟨hq,q.2.property⟩⟩)
  have hi : incDiskBox q' = q := rfl
  obtain ⟨R,hR,U,ou,E₀,le,W,ow,wu,F,ag,act,agree,inv⟩ := N.originalPrefix
  change (N.L q).val.1.2.val < β
  rw [←hi,agree q']
  exact act q'

/-- Density gives the non-strict bound everywhere; openness rules out equality
on the axis. Thus the entire original selected native window retains exactly β. -/
theorem outgoingOriginalWindowClock_lt (q : axisBox a N.radius) :
    outgoingOriginalWindowClock N q < β := by
  have hclosed : IsClosed {q : axisBox a N.radius | outgoingOriginalWindowClock N q ≤ β} :=
    isClosed_le (outgoingOriginalWindowClock_continuous N) continuous_const
  have hsub : {q : axisBox a N.radius | q.2.val ≠ 0} ⊆
      {q | outgoingOriginalWindowClock N q ≤ β} :=
    fun q hq => (outgoingOriginalWindowClock_regular_lt N q hq).le
  have hc := closure_minimal hsub hclosed
  rw [(original818_full_box_punctured_dense a N.radius).closure_eq] at hc
  have hr : range (outgoingOriginalWindowClock N) ⊆ Iic β := by
    rintro v ⟨w,rfl⟩
    exact hc (mem_univ w)
  have hop : IsOpen (range (outgoingOriginalWindowClock N)) := by
    simpa only [image_univ] using (outgoingOriginalWindowClock_isOpenMap N) univ isOpen_univ
  have hri : range (outgoingOriginalWindowClock N) ⊆ interior (Iic β) :=
    hop.subset_interior_iff.mpr hr
  simpa only [interior_Iic,mem_Iio] using hri ⟨q,rfl⟩

theorem outgoingD5ProductOpen_below_beta (q₀ : axisBox a N.radius)
    (v : outgoingD5ProductOpen N q₀) : v.val.2.val < β := by
  obtain ⟨q,hq⟩ := outgoingD5Target_is_lift N q₀ (outgoingD5ProductCap N q₀ v)
  have he : v.val = outgoingOriginalWindowProduct N q := by
    apply (outgoingFullCapHomeomorph x d n hn).injective
    apply Subtype.ext
    rw [outgoingOriginalWindowProduct_cap]
    exact hq.symm
  rw [he,outgoingOriginalWindowProduct_clock]
  exact outgoingOriginalWindowClock_lt N q

theorem outgoingD5ProductForward_below_beta (q₀ : axisBox a N.radius)
    (v : outgoingD5SourceOpen N q₀) : (outgoingD5ProductForward N q₀ v).2.val < β :=
  outgoingD5ProductOpen_below_beta N q₀ (outgoingD5ProductForwardOn N q₀ v)

#print axioms outgoingOriginalWindowClock_lt
#print axioms outgoingD5ProductOpen_below_beta
#print axioms outgoingD5ProductForward_below_beta

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
