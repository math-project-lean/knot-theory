import Local883TrueDistanceSmooth
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
theorem compact883_neighborhood (U:Set (Coord 4)) (oU:IsOpen U) (u:Coord 4) (hu:u∈U):
    ∃K:Set (Coord 4),IsCompact K ∧ K⊆U ∧ u∈interior K := by
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (oU.mem_nhds hu)
  have hhalf:0<r/2:=by positivity
  refine ⟨Metric.closedBall u (r/2),isCompact_closedBall _ _,?_,?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans sub
  · apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hhalf) Metric.ball_subset_closedBall

/-- An honest GC-distance isometry on ONE open chart and its inverse produce a local
smooth coordinate isomorphism. Source/target compact sets are constructed internally.
Every point of the same open sets is covered; no inference from one C∞ point is used. -/
theorem map883_GC_isometry_smooth_on
 (P T : MetricCoeff 4) (U O : Set (Coord 4)) (oU:IsOpen U) (oO:IsOpen O)
 (sP:∀i j,ContDiffOn ℝ ∞ (fun y=>P y i j) U) (pP:∀y∈U,(P y).PosDef)
 (sT:∀i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (pT:∀y∈O,(T y).PosDef)
 (E:OpenPartialHomeomorph (Coord 4) (Coord 4)) (A:Set (Coord 4)) (oA:IsOpen A)
 (As:A⊆E.source) (aU:A⊆U) (into:MapsTo E A O)
 (eq:∀a∈A,∀w∈A,intrinsicBoxDistance T O (E a) (E w)=intrinsicBoxDistance P U a w) :
 ContDiffOn ℝ ∞ (E:Coord 4→Coord 4) A ∧
 ContDiffOn ℝ ∞ (E.symm:Coord 4→Coord 4) (E '' A) := by
  let B:=E '' A
  have oB:IsOpen B:=E.isOpen_image_of_subset_source oA As
  have bT:B⊆E.target:=by rintro _ ⟨z,hz,rfl⟩; exact E.map_source (As hz)
  have bO:B⊆O:=by rintro _ ⟨z,hz,rfl⟩;exact into hz
  have bA:MapsTo E.symm B A:=by rintro _ ⟨z,hz,rfl⟩;simpa [E.left_inv (As hz)] using hz
  have iv : ∀b∈B,E (E.symm b)=b:=fun _ hb=>E.right_inv (bT hb)
  have iv' : ∀a∈A,E.symm (E a)=a:=fun _ ha=>E.left_inv (As ha)
  have eq' : ∀a∈B,∀w∈B,intrinsicBoxDistance P U (E.symm a) (E.symm w)=intrinsicBoxDistance T O a w := by
    intro a ha w hw
    simpa only [iv a ha,iv w hw] using (eq _ (bA ha) _ (bA hw)).symm
  constructor
  · intro u hu
    have hc:E u∈B:=⟨u,hu,rfl⟩
    obtain ⟨K,ck,ku,uk⟩:=compact883_neighborhood U oU u (aU hu)
    obtain ⟨L,cl,lo,cl₀⟩:=compact883_neighborhood O oO (E u) (into hu)
    obtain ⟨a,H,_,_,_,_,sm⟩:=local883_actual_GC_isometry_smooth P T U O K L B univ A B u (E u)
      oU ck ku uk sP pP oO cl lo cl₀ sT pT oB hc isOpen_univ dense_univ
      oA hu oB hc E E.symm rfl (iv' _ hu) (E.continuousAt (As hu)) (E.symm.continuousAt (bT hc)) iv eq
    exact sm.contDiffWithinAt
  · intro c hc
    have hu:=bA hc
    obtain ⟨K,ck,ku,uk⟩:=compact883_neighborhood O oO c (bO hc)
    obtain ⟨L,cl,lo,cl₀⟩:=compact883_neighborhood U oU (E.symm c) (aU hu)
    obtain ⟨a,H,_,_,_,_,sm⟩:=local883_actual_GC_isometry_smooth T P O U K L A univ B A c (E.symm c)
      oO ck ku uk sT pT oU cl lo cl₀ sP pP oA hu isOpen_univ dense_univ
      oB hc oA hu E.symm E rfl (iv _ hc) (E.symm.continuousAt (bT hc)) (E.continuousAt (As hu)) iv' eq'
    exact sm.contDiffWithinAt
#print axioms map883_GC_isometry_smooth_on
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
