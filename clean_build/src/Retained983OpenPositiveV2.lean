import Retained983Native
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06.Reentry981 GG02.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}
/-- The two actual center weights select genuine sign-open coordinate neighborhoods.
No raw orientation assumption is made on the original charts. -/
theorem retained983_open_positive (F:OrbifoldTransition E C C') (z:Model 4)
    {U:Set (Model 4)} (hU:IsOpen U) (hz:z∈U) (sub:U⊆F.change.source) :
    let a := normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z)
    let b := normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z))
    ∃ V:Set (Model 4), IsOpen V ∧ z∈V ∧ V⊆U ∧
      ∀v∈V, 0<(fderiv ℝ (retained950NativeNormalized F a b) (retained950NativeGauge a v)).det := by
  let ws:=fun v=>normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n v)
  let wt:=fun v=>normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change v))
  have cs:ContinuousOn ws F.change.source :=
    (source910_cover_evaluated_density G n C.chart).1.mono F.source_subset
  have ct:ContinuousOn wt F.change.source :=
    (source910_cover_evaluated_density G n C'.chart).1.comp F.change.continuousOn
      (fun v hv=>F.target_subset (F.change.map_source hv))
  have ns:ws z≠0 := (source910_cover_evaluated_density G n C.chart).2 z (F.source_subset (sub hz))
  have nt:wt z≠0 := (source910_cover_evaluated_density G n C'.chart).2 _
    (F.target_subset (F.change.map_source (sub hz)))
  have hs:ContinuousAt (fun v=>axis953Sign (ws z)*ws v) z :=
    continuousAt_const.mul ((cs z (sub hz)).continuousAt (F.change.open_source.mem_nhds (sub hz)))
  have ht:ContinuousAt (fun v=>axis953Sign (wt z)*wt v) z :=
    continuousAt_const.mul ((ct z (sub hz)).continuousAt (F.change.open_source.mem_nhds (sub hz)))
  have posS : {v | 0<axis953Sign (ws z)*ws v}∈𝓝 z := hs (Ioi_mem_nhds (axis953_sign_at_center ns))
  have posT : {v | 0<axis953Sign (wt z)*wt v}∈𝓝 z := ht (Ioi_mem_nhds (axis953_sign_at_center nt))
  obtain ⟨V,hV,op,mem⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz) (Filter.inter_mem posS posT))
  refine ⟨V,op,mem,fun v hv=>(hV hv).1,?_⟩
  intro v hv
  exact retained950_native_normalized_positive F v (sub (hV hv).1) (ws z) (wt z)
    (hV hv).2.1 (hV hv).2.2
#print axioms retained983_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
