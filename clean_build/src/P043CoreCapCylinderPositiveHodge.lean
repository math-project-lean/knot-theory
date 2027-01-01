import P043CoreCapCylinderPositiveMetric
import P053E29OriginalCalibratedHodgeOperator
import P037BandFieldBase


/-! Genuine self-duality through the original positive cap/cylinder
coordinates, in both actual directions and after multiplication by the
real cutoff. The orientation and metric hypotheses are discharged here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPositiveHodge
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037ActualNative P037OriginalFlat P037BandFields P037BandCoordinates
open P037MetricGluing P037Hodge P037Matching P043CoreCapCylinderPositiveMetric

universe u v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem inverse_positive (T : E4≃L[ℝ]E4) (hT : 0<T.toLinearMap.det) :
    0 < T.symm.toLinearMap.det := by
  have hmul : T.toLinearMap.det*T.symm.toLinearMap.det=1 :=
    T.toLinearEquiv.det_mul_det_symm
  have hprod : 0 < T.toLinearMap.det*T.symm.toLinearMap.det :=
    hmul.symm ▸ (show (0 : ℝ)<1 by norm_num)
  exact (mul_pos_iff_of_pos_left hT).mp hprod

theorem inverse_derivative (R : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞)
    (T : E4≃L[ℝ]E4) (z : E4) (hz : z∈R.source)
    (hT : fderiv ℝ R z=T.toContinuousLinearMap) :
    fderiv ℝ R.symm (R z)=T.symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  apply T.injective
  have ht : fderiv ℝ R (R.symm (R z)) (fderiv ℝ R.symm (R z) v)=v := by
    have hp := partial_right_tangent 𝓘(ℝ,E4) 𝓘(ℝ,E4) R (R z) (R.map_source hz) v
    simp only [mfderiv_eq_fderiv] at hp
    change fderiv ℝ R (R.symm (R z)) (fderiv ℝ R.symm (R z) v)=v at hp
    exact hp
  have hpoint : R.symm (R z)=z := R.left_inv hz
  have hd : fderiv ℝ R (R.symm (R z))=T.toContinuousLinearMap :=
    (congrArg (fun p : E4=>fderiv ℝ R p) hpoint).trans hT
  have hslot := congrArg
    (fun A : E4→L[ℝ]E4=>A (fderiv ℝ R.symm (R z) v)) hd
  have hread : T (fderiv ℝ R.symm (R z) v)=v := hslot.symm.trans ht
  exact hread.trans (T.apply_symm_apply v).symm

theorem selfDual_smul (g : E4→L[ℝ]E4→L[ℝ]ℝ) (c : ℝ)
    (A : E4 [⋀^Fin 2]→L[ℝ]V) (hA : calibratedHodge nativeBasis g 1 A=A) :
    calibratedHodge nativeBasis g 1 (c•A)=c•A := by
  rw [←P039CalibratedHodge.starOperator_actual nativeBasis V g (c•A),map_smul,
    P039CalibratedHodge.starOperator_actual,hA]

theorem isometry_selfDual (g h : E4→L[ℝ]E4→L[ℝ]ℝ) (T : E4≃L[ℝ]E4)
    (hT : 0<T.toLinearMap.det) (hmetric : ∀v w,h (T v) (T w)=g v w)
    (A : E4 [⋀^Fin 2]→L[ℝ]V) (hA : calibratedHodge nativeBasis h 1 A=A) (c : ℝ) :
    calibratedHodge nativeBasis g 1 (c•A.compContinuousLinearMap T.toContinuousLinearMap)=
      c•A.compContinuousLinearMap T.toContinuousLinearMap := by
  apply selfDual_smul g c
  have hp := calibratedHodge_pullback nativeBasis g h T (LinearIsometryEquiv.refl ℝ V)
    1 1 (by norm_num) (by norm_num) (by simpa only [one_mul,mul_one] using hT) hmetric A
  rw [hA] at hp
  exact hp

theorem inverse_isometry_selfDual (g h : E4→L[ℝ]E4→L[ℝ]ℝ) (T : E4≃L[ℝ]E4)
    (hT : 0<T.toLinearMap.det) (hmetric : ∀v w,h (T v) (T w)=g v w)
    (A : E4 [⋀^Fin 2]→L[ℝ]V) (hA : calibratedHodge nativeBasis g 1 A=A) (c : ℝ) :
    calibratedHodge nativeBasis h 1 (c•A.compContinuousLinearMap T.symm.toContinuousLinearMap)=
      c•A.compContinuousLinearMap T.symm.toContinuousLinearMap := by
  refine isometry_selfDual h g T.symm (inverse_positive T hT) ?_ A hA c
  intro v w
  have hh := hmetric (T.symm v) (T.symm w)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

section Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "h" => P037ProductOriented.incomingCylinderMetric x d n hn S hS

theorem incoming_toCap (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source)
    (A : E4 [⋀^Fin 2]→L[ℝ]V)
    (hA : letI := CS;calibratedHodge nativeBasis
      ((h).tensor ((ia.1,-ia.2),b) (incoming x d n hn S anchor B ia a b z)) 1 A=A) (c : ℝ) :
    calibratedHodge nativeBasis ((g).tensor (.inr ia,a) z) 1
      (c•A.compContinuousLinearMap (reflection a b).toContinuousLinearMap)=
      c•A.compContinuousLinearMap (reflection a b).toContinuousLinearMap := by
  letI := CS
  exact isometry_selfDual _ _ (reflection a b)
    (incoming_positive x d n hn S anchor B ia a b z hz)
    (incoming_metric x d n hn S anchor B hS ia a b z hz) A hA c

theorem incoming_toCylinder (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source)
    (A : E4 [⋀^Fin 2]→L[ℝ]V)
    (hA : calibratedHodge nativeBasis ((g).tensor (.inr ia,a) z) 1 A=A) (c : ℝ) : letI := CS;
    calibratedHodge nativeBasis
      ((h).tensor ((ia.1,-ia.2),b) (incoming x d n hn S anchor B ia a b z)) 1
      (c•A.compContinuousLinearMap (reflection a b).symm.toContinuousLinearMap)=
      c•A.compContinuousLinearMap (reflection a b).symm.toContinuousLinearMap := by
  letI := CS
  exact inverse_isometry_selfDual _ _ (reflection a b)
    (incoming_positive x d n hn S anchor B ia a b z hz)
    (incoming_metric x d n hn S anchor B hS ia a b z hz) A hA c
end Incoming

section Outgoing
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "h" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B

theorem outgoing_toCap (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source)
    (A : E4 [⋀^Fin 2]→L[ℝ]V)
    (hA : letI := CS;calibratedHodge nativeBasis
      ((h).tensor ((ia.1,-ia.2),b) (outgoing x d n hn S anchor B hS ia a b z)) 1 A=A) (c : ℝ) :
    calibratedHodge nativeBasis ((g).tensor (.inr ia,a) z) 1
      (c•A.compContinuousLinearMap (reflection a b).toContinuousLinearMap)=
      c•A.compContinuousLinearMap (reflection a b).toContinuousLinearMap := by
  letI := CS
  exact isometry_selfDual _ _ (reflection a b)
    (outgoing_positive x d n hn S anchor B hS ia a b z hz)
    (outgoing_metric x d n hn S anchor B hS ia a b z hz) A hA c

theorem outgoing_toCylinder (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source)
    (A : E4 [⋀^Fin 2]→L[ℝ]V)
    (hA : calibratedHodge nativeBasis ((g).tensor (.inr ia,a) z) 1 A=A) (c : ℝ) : letI := CS;
    calibratedHodge nativeBasis
      ((h).tensor ((ia.1,-ia.2),b) (outgoing x d n hn S anchor B hS ia a b z)) 1
      (c•A.compContinuousLinearMap (reflection a b).symm.toContinuousLinearMap)=
      c•A.compContinuousLinearMap (reflection a b).symm.toContinuousLinearMap := by
  letI := CS
  exact inverse_isometry_selfDual _ _ (reflection a b)
    (outgoing_positive x d n hn S anchor B hS ia a b z hz)
    (outgoing_metric x d n hn S anchor B hS ia a b z hz) A hA c
end Outgoing

#print axioms incoming_toCap
#print axioms incoming_toCylinder
#print axioms outgoing_toCap
#print axioms outgoing_toCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPositiveHodge
