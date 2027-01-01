import Pullback981Chain
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG06 GG13
open GG06.Reentry981
universe u
variable {K:Representative} {d:ImmersedDisk K} {G:Geometry d}
 {E:FramedSU2Bundle.{u} d G} {n:ℕ} {omega:ℝ} {C C':OrbifoldChart E n omega}

/-- Exact original chart densities, not an assumed orientation of F.change. -/
theorem retained950_regular_density (F:OrbifoldTransition E C C')
 (z:Model 4) (hz:z∈F.change.source) (off:normalProjection z≠0) :
 normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z)) *
   (fderiv ℝ F.change z).det =
 normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z) :=by
 let :=G.ambientCharts
 let :=G.ambientManifold
 let :=G.ambientT2
 have sz:=F.source_subset hz
 have tz:=F.target_subset (F.change.map_source hz)
 have point:=F.base_agreement z hz
 have toff:normalProjection (F.change z)≠0:=by
  intro zero
  have surf:uniformizingMap G n C'.chart (F.change z)∈range (surfaceMap d):=
   (actualUniformizingMap_surface_iff G n C'.chart _ tz).mpr zero
  rw [point] at surf
  exact off ((actualUniformizingMap_surface_iff G n C.chart z sz).mp surf)
 have germ:(uniformizingMap G n C'.chart ∘ F.change)=ᶠ[𝓝 z] uniformizingMap G n C.chart:=
  Filter.eventuallyEq_of_mem (F.change.open_source.mem_nhds hz) (fun y hy=>F.base_agreement y hy)
 have df:DifferentiableAt ℝ F.change z:=
  (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
 have dn:MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) (normalUniformizingCoordinates n) (F.change z):=
  (contMDiffAt_iff_contDiffAt.mpr (normalUniformizingCoordinates_contDiffAt n toff)).mdifferentiableAt (by simp)
 have dc:MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) C'.chart.chart (normalUniformizingCoordinates n (F.change z)):=
  (C'.chart.smooth.contMDiffAt (C'.chart.chart.open_source.mem_nhds tz)).mdifferentiableAt (by simp)
 have dt:MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) (uniformizingMap G n C'.chart) (F.change z):=
  dc.comp (F.change z) dn
 let D:Model 4→L[ℝ]Model 4:=fderiv ℝ F.change z
 let T:Model 4→L[ℝ]Model 4:=mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (uniformizingMap G n C'.chart) (F.change z)
 let S:Model 4→L[ℝ]Model 4:=mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (uniformizingMap G n C.chart) z
 have chain:T.comp D=S:=by
  have h:=mfderiv_comp z dt (mdifferentiableAt_iff_differentiableAt.mpr df)
  rw [mfderiv_eq_fderiv] at h
  exact h.symm.trans (germ.mfderiv_eq (I:=𝓘(ℝ,Model 4)) (I':=𝓡 4))
 let b:=EuclideanSpace.basisFun (Fin 4) ℝ
 let A:Model 4 [⋀^Fin 4]→L[ℝ]ℝ:=
  (G.ambientOrientation.topForm (uniformizingMap G n C'.chart (F.change z))).compContinuousLinearMap T
 have ht:A b=(n:ℝ)*normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z)):=
  pullback910_original_uniformizing_ordered G n C'.chart _ tz toff
 have hs:=pullback910_original_uniformizing_ordered G n C.chart z sz off
 have eval:A (fun i=>D (b i))=(n:ℝ)*normalAmbientOrientationCoefficient G C.chart (normalUniformizingCoordinates n z):=by
  change G.ambientOrientation.topForm (uniformizingMap G n C'.chart (F.change z))
   (fun i=>T (D (b i)))=_
  have eq:(fun i=>T (D (b i)))=(fun i=>S (b i)):=by
   funext i
   exact congrArg (fun L:Model 4→L[ℝ]Model 4=>L (b i)) chain
  rw [eq,point]
  exact hs
 rw [pullback910_ordered_factor A D,ht] at eval
 apply mul_left_cancel₀ (ne_of_gt (Nat.cast_pos.mpr C.positive_order) : (n:ℝ)≠0)
 calc
  (n:ℝ)*(normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z)) * (fderiv ℝ F.change z).det)
   = D.det*((n:ℝ)*normalAmbientOrientationCoefficient G C'.chart (normalUniformizingCoordinates n (F.change z))) :=by ring
  _ = _ :=eval
#print axioms retained950_regular_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry981
