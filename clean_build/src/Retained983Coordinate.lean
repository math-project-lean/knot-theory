import Original983Frame
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG02.Reentry981 GG06.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}

open GC03
/-- The actual retained transition in the original fixed coordinate frame. -/
def retained950CoordinateTransition (F:OrbifoldTransition E C C') :
 OpenPartialHomeomorph (Coord 4) (Coord 4):=
 native950FrameConjugate original891SourceFrame.symm F.change

theorem retained950_coordinate_density (F:OrbifoldTransition E C C')
 (x:Coord 4) (hx:original891SourceFrame x∈F.change.source) :
 let e:=original891SourceFrame
 let P:=retained950CoordinateTransition F
 (normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (e (P x))) *
   (fderiv ℝ P x).det) /
 normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n (e x))=1 :=by
 let e:=original891SourceFrame
 have hp:DifferentiableAt ℝ F.change (e x):=
  (F.smooth.contDiffAt (F.change.open_source.mem_nhds hx)).differentiableAt (by simp)
 have hd:=native950_frame_conjugate_det e.symm F.change (e x) hp
 simp only [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_symm] at hd
 have he:e (retained950CoordinateTransition F x)=F.change (e x):=by
  change e (e.symm (F.change (e x)))=F.change (e x)
  exact e.apply_symm_apply _
 change (normalAmbientOrientationCoefficient G C'.chart
  (normalUniformizingCoordinates n (e (retained950CoordinateTransition F x))) *
  (fderiv ℝ (retained950CoordinateTransition F) x).det) / _=1
 rw [he]
 change (normalAmbientOrientationCoefficient G C'.chart
  (normalUniformizingCoordinates n (F.change (e x))) *
  (fderiv ℝ (fun v=>e.symm (F.change (e v))) x).det) / _=1
 rw [hd]
 exact retained950_calibrated_one F (e x) hx

/-- The two gauges are selected from the actual source and target top-form densities. -/
theorem retained950_gauge_neighborhoods (F:OrbifoldTransition E C C')
 (z:Model 4) (hz:z∈F.change.source) :
 let e:=original891SourceFrame
 let ws:=fun v:Coord 4=>normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n (e v))
 let wt:=fun v:Coord 4=>normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (e v))
 ∃ A B:Set (Coord 4), IsOpen A ∧ IsOpen B ∧ e.symm z∈A ∧ e.symm (F.change z)∈B ∧
 A⊆e ⁻¹' uniformizingSource G n C.chart ∧ B⊆e ⁻¹' uniformizingSource G n C'.chart ∧
 (∀x∈A,0<axis953Sign (ws (e.symm z))*ws x) ∧
 (∀x∈B,0<axis953Sign (wt (e.symm (F.change z)))*wt x) :=by
 let e:=original891SourceFrame
 let ws:=fun v:Coord 4=>normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n (e v))
 let wt:=fun v:Coord 4=>normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (e v))
 have hs:e.symm z∈e ⁻¹' uniformizingSource G n C.chart:=by
  change e (e.symm z)∈uniformizingSource G n C.chart
  rw [e.apply_symm_apply]
  exact F.source_subset hz
 have ht:e.symm (F.change z)∈e ⁻¹' uniformizingSource G n C'.chart:=by
  change e (e.symm (F.change z))∈uniformizingSource G n C'.chart
  rw [e.apply_symm_apply]
  exact F.target_subset (F.change.map_source hz)
 have cs:ContinuousOn ws (e ⁻¹' uniformizingSource G n C.chart):=
  (source910_cover_evaluated_density G n C.chart).1.comp e.continuous.continuousOn (fun _ h=>h)
 have ct:ContinuousOn wt (e ⁻¹' uniformizingSource G n C'.chart):=
  (source910_cover_evaluated_density G n C'.chart).1.comp e.continuous.continuousOn (fun _ h=>h)
 obtain ⟨A,oa,ha,sa,pa⟩:=axis953_open_positive_weight
  ((uniformizingSource_isOpen G n C.chart).preimage e.continuous) hs cs
  ((source910_cover_evaluated_density G n C.chart).2 _ hs)
 obtain ⟨B,ob,hb,sb,pb⟩:=axis953_open_positive_weight
  ((uniformizingSource_isOpen G n C'.chart).preimage e.continuous) ht ct
  ((source910_cover_evaluated_density G n C'.chart).2 _ ht)
 exact ⟨A,B,oa,ob,ha,hb,sa,sb,pa,pb⟩
#print axioms retained950_coordinate_density
#print axioms retained950_gauge_neighborhoods
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
