import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Parameter

/- Same fixed GG14 unit. Joint time/basepoint regularity uses a FIXED auxiliary
interval and fixed endpoint evaluation. Variable-time evaluation on C0 profiles
is never declared smooth. Literal ODE identification and stage assembly are
separate subsequent obligations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance endpointEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance endpointEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance endpointOperatorNormedGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance endpointOperatorNormedSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def scaledCoordinateDomain (p : Completion.Surface d) (k : Fin 4) :
    Set ((Model 4 × ℝ) × ℝ) :=
  {w | (w.1.1,w.1.2*w.2) ∈ coordinateParameterDomain S p k}

def scaledCoordinateOperator (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) (w : (Model 4 × ℝ) × ℝ) : ActualModelEnd →L[ℝ] ActualModelEnd :=
  w.1.2 • coordinateOperator S hS p k (w.1.1,w.1.2*w.2)

theorem scaledCoordinateOperator_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) :
    ContDiffOn ℝ ∞ (scaledCoordinateOperator S hS p k) (scaledCoordinateDomain S p k) := by
  have hz : ContDiff ℝ ∞ (fun w : (Model 4 × ℝ) × ℝ => w.1.1) :=
    contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun w : (Model 4 × ℝ) × ℝ => w.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hm : ContDiff ℝ ∞ (fun w : (Model 4 × ℝ) × ℝ => (w.1.1,w.1.2*w.2)) :=
    hz.prodMk (ht.mul contDiff_snd)
  have hC := (coordinateOperator_smooth S hS p k).comp hm.contDiffOn
    (by intro w hw; exact hw)
  exact ht.contDiffOn.smul hC

def scaledCoefficientProfile (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) : Model 4 × ℝ → C(Icc (0 : ℝ) 1, ActualModelEnd →L[ℝ] ActualModelEnd) :=
  intervalProfile (scaledCoordinateOperator S hS p k) 0 1

theorem scaledCoefficientProfile_smoothOn (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k) :
    ContDiffOn ℝ ∞ (scaledCoefficientProfile S hS p k) U :=
  intervalProfile_smoothOn (scaledCoordinateOperator S hS p k) 0 1 hU hV hI
    ((scaledCoordinateOperator_smooth S hS p k).mono hbox)

theorem scaledCoefficientProfile_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) :
    scaledCoefficientProfile S hS p k (z,0) = 0 := by
  have hz : ((Icc (0 : ℝ) 1).domRestrict (fun s =>
      scaledCoordinateOperator S hS p k ((z,0),s))) =
      (↑(0 : C(Icc (0 : ℝ) 1, ActualModelEnd →L[ℝ] ActualModelEnd))) := by
    funext s
    apply ContinuousLinearMap.ext
    intro F
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • (_ : AdjointModel) = (0 : AdjointModel)
    exact zero_smul ℝ _
  unfold scaledCoefficientProfile intervalProfile
  rw [hz]
  exact ContinuousMap.mkD_eq_self

def scaledEndpoint (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) (zt : Model 4 × ℝ) : ActualModelEnd :=
  volterraProfileSolution 0 1 (by norm_num) (scaledCoefficientProfile S hS p k zt)
    (ContinuousMap.const _ (ContinuousLinearMap.id ℝ AdjointModel)) ⟨1,by constructor <;> norm_num⟩

theorem scaledEndpoint_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) :
    scaledEndpoint S hS p k (z,0) = ContinuousLinearMap.id ℝ AdjointModel := by
  let q : C(Icc (0 : ℝ) 1, ActualModelEnd) :=
    ContinuousMap.const _ (ContinuousLinearMap.id ℝ AdjointModel)
  have hq : q = q + volterraOperator 0 1 (by norm_num)
      (0 : C(Icc (0 : ℝ) 1, ActualModelEnd →L[ℝ] ActualModelEnd)) q := by
    apply ContinuousMap.ext
    intro s
    simp only [ContinuousMap.add_apply, volterraOperator_apply,
      ContinuousMap.zero_apply, ContinuousLinearMap.zero_apply,
      intervalIntegral.integral_zero, add_zero]
  have h := volterraProfileSolution_unique 0 1 (by norm_num)
    (0 : C(Icc (0 : ℝ) 1, ActualModelEnd →L[ℝ] ActualModelEnd))
    (by simp) q q hq
  have he := congrArg (fun F : C(Icc (0 : ℝ) 1, ActualModelEnd) =>
    F ⟨1, by constructor <;> norm_num⟩) h
  simpa only [scaledEndpoint, scaledCoefficientProfile_zero, q,
    ContinuousMap.const_apply] using he

theorem scaledEndpoint_smoothAt (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {zt : Model 4 × ℝ} (hzt : zt ∈ U)
    (hsmall : ‖scaledCoefficientProfile S hS p k zt‖ < 1) :
    ContDiffAt ℝ ∞ (scaledEndpoint S hS p k) zt := by
  have hA := (scaledCoefficientProfile_smoothOn S hS p k hU hV hI hbox).contDiffAt
    (hU.mem_nhds hzt)
  have hsol := (volterraProfileSolution_smoothAt 0 1 (by norm_num)
    (scaledCoefficientProfile S hS p k zt) (by simpa using hsmall)
    (ContinuousMap.const _ (ContinuousLinearMap.id ℝ AdjointModel))).comp zt hA
  exact (ContinuousMap.evalCLM (M := ActualModelEnd) ℝ
    (⟨1,by constructor <;> norm_num⟩ : Icc (0 : ℝ) 1)).contDiff.contDiffAt.comp zt hsol

/- At the zero-length segment the smallness condition is discharged, not
added to the geometric input. The previous theorem then gives joint local
regularity, with all external coordinate parameters retained. -/
theorem scaledEndpoint_smoothAt_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {z : Model 4} (hz : (z,0) ∈ U) :
    ContDiffAt ℝ ∞ (scaledEndpoint S hS p k) (z,0) := by
  apply scaledEndpoint_smoothAt S hS p k hU hV hI hbox hz
  rw [scaledCoefficientProfile_zero]
  norm_num

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledCoordinateOperator_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledCoefficientProfile_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledEndpoint_smoothAt

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledEndpoint_zero

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledEndpoint_smoothAt_zero
