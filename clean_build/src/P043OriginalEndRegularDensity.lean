import P043OriginalEndInverseReadback
import P036NativeChartGlobalization
import P037CalibratedDenseExtension

/-! Density on the actual positive native cylinder follows from its
genuine original normal-coordinate lifts and the preserved original
off-axis density. The region where the rotation entry vanishes is included
directly, so no separate outgoing boundary-density hypothesis is needed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043OriginalEndRegularDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P043OriginalEndReferenceTransport
universe u v w w'
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  {S : ASDSetup.Raw.{u} d n omega}
  {Y : Type v} [TopologicalSpace Y]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w'} [TopologicalSpace H] [ChartedSpace H Y]
  {I : ModelWithCorners ℝ E H} {pi : Y → UnitS3} {side : Bool}

def regular : Set (Y×ℝ) := {p | pi p.1∉range (endKnot (K:=K) side)}

theorem in_lift {s : Completion.Surface d} (L : ReferenceLift S I pi side s)
    (U : Set (Y×ℝ)) (hU : IsOpen U) (hUL : U⊆L.chart.source) :
    U⊆closure (U∩regular (pi:=pi) (K:=K) (side:=side)) := by
  intro p hp
  let V := L.chart '' U
  have hV : IsOpen V := L.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hUL
  have hVD : V⊆(originalNativeAtlas S).domain (.inl s) := by
    rintro z ⟨q,hq,rfl⟩
    exact L.maps (hUL hq)
  have hd := originalNativeOpenSource_subset_closure_offAxis S (.inl s) hV hVD
  have hc : L.chart p∈closure (V∩originalNativeOffAxisSet S (.inl s)) := hd ⟨p,hp,rfl⟩
  have hs : ContinuousAt L.chart.symm (L.chart p) :=
    L.chart.symm.toOpenPartialHomeomorph.continuousOn.continuousAt
      (L.chart.open_target.mem_nhds (L.chart.map_source (hUL hp)))
  have hm := mem_closure_image hs hc
  have himage : L.chart.symm '' (V∩originalNativeOffAxisSet S (.inl s))⊆
      U∩regular (pi:=pi) (K:=K) (side:=side) := by
    rintro q ⟨z,⟨⟨p',hp',hz⟩,hoff⟩,rfl⟩
    have hzt : z∈L.chart.target := hz ▸ L.chart.map_source (hUL hp')
    have hread : L.chart.symm z=p' := hz ▸ L.chart.left_inv (hUL hp')
    refine ⟨hread.symm ▸ hp',?_⟩
    exact inverse_regular L z hzt hoff
  have hh := closure_mono himage hm
  have hi : L.chart.symm (L.chart p)=p := L.chart.left_inv (hUL hp)
  rwa [hi] at hh

/-- This is a subset of the same actual cylinder, not a replacement
carrier. Its first part is the open region where the cutoff is zero. -/
def known : Set (Y×ℝ) := {p | p.2<2}∪regular (pi:=pi) (K:=K) (side:=side)

theorem known_dense
    (lifts : ∀(y : Y)(c : Circle),pi y=endKnot (K:=K) side c →
      ∀(t : Completion.PositiveTime),1<t.val →
      ∃(s : Completion.Surface d)(L : ReferenceLift S I pi side s),(y,t.val)∈L.chart.source) :
    Dense (known (pi:=pi) (K:=K) (side:=side)) := by
  intro p
  by_cases hp : p∈known (pi:=pi) (K:=K) (side:=side)
  · exact subset_closure hp
  have ht : 2≤p.2 := by
    by_contra h
    exact hp (Or.inl (lt_of_not_ge h))
  have haxis : pi p.1∈range (endKnot (K:=K) side) := by
    by_contra h
    exact hp (Or.inr h)
  obtain ⟨c,hc⟩ := haxis
  let t : Completion.PositiveTime := ⟨p.2,by
    change (0 : ℝ) < p.2
    linarith only [ht]⟩
  obtain ⟨s,L,hL⟩ := lifts p.1 c hc.symm t (by change 1<p.2;linarith)
  have h := in_lift L L.chart.source L.chart.open_source (Subset.refl _) hL
  exact closure_mono (fun q hq=>Or.inr hq.2) h

theorem chart_dense {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    (C : OpenPartialHomeomorph M F) (O : Set M) (hO : Dense O)
    (U : Set F) (hU : IsOpen U) (hUC : U⊆C.target) :
    U⊆closure (U∩(C.target∩C.symm ⁻¹' O)) := by
  intro z hz
  have hd : Dense {q : U | C.symm q.val∈O} :=
    P037Calibration.dense_inverse_chart C U hU hUC O hO
  have hc := mem_closure_image (continuous_subtype_val.continuousAt (x:=⟨z,hz⟩))
    (hd (⟨z,hz⟩ : U))
  apply closure_mono _ hc
  rintro q ⟨p,hp,rfl⟩
  exact ⟨p.property,hUC p.property,hp⟩

#print axioms in_lift
#print axioms known_dense
end KnotHolonomy.P043OriginalEndRegularDensity
