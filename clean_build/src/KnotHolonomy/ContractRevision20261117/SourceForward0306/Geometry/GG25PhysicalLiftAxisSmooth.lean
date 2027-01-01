import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeIsometrySmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GC03 GC04 GC05
theorem real_isometry_smooth_at (hS : S.GeometryConditions) (U V : Set (Model 4)) (oU : IsOpen U) (oV : IsOpen V)
    (f g : Model 4 → Model 4) (c : Model 4) (hc : c∈U) (hv : f c∈V)
    (cf : ContinuousAt f c) (cg : ContinuousAt g (f c)) (inv : g (f c)=c)
    (ri : LeftInvOn f g V) (law : ∀ a∈U,∀ b∈U, nativePieceDistance x d S p₂ V (f a) (f b) = nativePieceDistance x d S p₁ U a b) :
    ContDiffAt ℝ ∞ f c := by
  let e : Coord 4 ≃L[ℝ] Model 4 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  let F := e.symm ∘ f ∘ e
  let G := e.symm ∘ g ∘ e
  let q := e.symm c
  have eq : e q = c := e.apply_symm_apply _
  have eF (z) : e (F z)=f (e z) := e.apply_symm_apply _
  have eG (z) : e (G z)=g (e z) := e.apply_symm_apply _
  have Fc : ContinuousAt F q := e.symm.continuousAt.comp ((eq ▸ cf).comp e.continuousAt)
  have Gc : ContinuousAt G (F q) := e.symm.continuousAt.comp ((by rwa [eF,eq] : ContinuousAt g (e (F q))).comp e.continuousAt)
  have sm := coord_isometry_is_smooth x d S p₁ p₂ hS e U V oU oV F G q (eq ▸ hc) (by rwa [eF,eq]) Fc Gc
    (by apply e.injective; rw [eG,eF,eq,inv]) (fun z hz => by apply e.injective; rw [eF,eG,ri hz])
    (fun a ha b hb => by rw [eF,eF]; exact law _ ha _ hb)
  have out := e.contDiff.contDiffAt.comp c (sm.comp c e.symm.contDiff.contDiffAt)
  simpa [F,Function.comp_def,q] using out

theorem exists_actual_axis_smooth_seam (hS : S.GeometryConditions) (a b : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
    ∃ U V : Set (Model 4), IsOpen U ∧ IsOpen V ∧ a.val∈U ∧ b.val∈V ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      MapsTo (boxTotal f) U V ∧ MapsTo (boxTotal g) V U ∧
      LeftInvOn (boxTotal g) (boxTotal f) U ∧ LeftInvOn (boxTotal f) (boxTotal g) V ∧
      (∀ z∈U, ContDiffAt ℝ ∞ (boxTotal f) z) ∧ ∀ z∈V, ContDiffAt ℝ ∞ (boxTotal g) z := by
  obtain ⟨r,s,f,g,U,V,ou,ov,au,bv,fu,fv,pf,pg,mf,mg,lt,rt,iso⟩ :=
    exists_actualAllPointDistance x d S p₁ p₂ hS a b ha hb hq
  refine ⟨r,s,f,g,U,V,ou,ov,au,bv,pf,pg,mf,mg,lt,rt,?_,?_⟩
  · intro z hz
    exact real_isometry_smooth_at x d S p₁ p₂ hS U V ou ov _ _ z hz (mf hz)
      (boxTotal_contAt f z (fu hz)) (boxTotal_contAt g _ (fv (mf hz))) (lt hz) rt iso
  · intro z hz
    apply real_isometry_smooth_at x d S p₂ p₁ hS V U ov ou _ _ z hz (mg hz)
      (boxTotal_contAt g z (fv hz)) (boxTotal_contAt f _ (fu (mg hz))) (rt hz) lt
    intro z hz t ht
    have h := iso _ (mg hz) _ (mg ht)
    rwa [rt hz,rt ht,eq_comm] at h
#print axioms exists_actual_axis_smooth_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
