import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalAxialLieAutomorphism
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
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance gluedOriginalNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gluedOriginalNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
open GG16
include hS hAb hPositive D20 post in
theorem actual_outgoing_glued_field (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v),
    (∀ t ∈ U, u t = t ∧ v t = boxTotal f t) ∧
    ∃ (O : Set (Model 4)) (J : Model 4 → ActualModelEnd), IsOpen O ∧
      (∀ c, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true → c∈O) ∧
      ContinuousOn J O ∧
      (∀ t∈O, normalProjection t ≠ 0 → ∀ l, J t l = gaugeAlong x d S p₁ p₂ u v dat t l) ∧
      ∀ t∈O, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel, (∀ l, E l=J t l) ∧
        ∀ i j, E (actualModelBracket i j)=actualModelBracket (E i) (E j) := by
  classical
  obtain ⟨u,v,dat,uv,all⟩ := original_outgoing_axial_lie_automorphism x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  let I := {c : Model 4 // boxFits a r c ∧ F₁ c ∈ actualEndOpen S.completion true}
  choose R pos A L lip reg frame using (fun c : I => all c.val c.property.1 c.property.2)
  let B := fun c : I => Metric.ball c.val (R c)
  let O := ⋃ c, B c
  have oo : IsOpen O := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have chooseC : ∀ t∈O, ∃ c, t∈B c := fun _ ht => mem_iUnion.mp ht
  let J := fun t => if h : t∈O then A (chooseC t h).choose t else 0
  have comp (i j : I) : EqOn (A i) (A j) (B i ∩ B j) := by
    let T := (B i ∩ B j) ∩ {z : Model 4 | normalProjection z ≠ 0}
    have eq : EqOn (A i) (A j) T := by
      intro z hz; apply ContinuousLinearMap.ext; intro l
      exact (reg i z hz.1.1 hz.2 l).trans (reg j z hz.1.2 hz.2 l).symm
    exact (eq.closure (A i).continuous (A j).continuous).mono
      (actualNormalComplement_dense.open_subset_closure_inter (Metric.isOpen_ball.inter Metric.isOpen_ball))
  have agree (i : I) : EqOn J (A i) (B i) := by
    intro t ht
    have h : t∈O := mem_iUnion.mpr ⟨i,ht⟩
    simpa only [J,dif_pos h] using comp (chooseC t h).choose i ⟨(chooseC t h).choose_spec,ht⟩
  refine ⟨u,v,dat,uv,O,J,oo,?_,?_,?_,?_⟩
  · intro c hc he; let i : I := ⟨c,hc,he⟩
    exact mem_iUnion.mpr ⟨i,Metric.mem_ball_self (pos i)⟩
  · intro t ht; obtain ⟨i,hi⟩ := chooseC t ht
    exact ((A i).continuous.continuousAt.congr (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hi) (fun z hz => (agree i hz).symm))).continuousWithinAt
  · intro t ht n l; obtain ⟨i,hi⟩ := chooseC t ht
    rw [agree i hi]; exact reg i t hi n l
  · intro t ht; obtain ⟨i,hi⟩ := chooseC t ht
    obtain ⟨E,e,b,_⟩ := frame i t hi
    exact ⟨E,fun l => (e l).trans (congrArg (fun M : ActualModelEnd => M l) (agree i hi).symm),b⟩
#print axioms actual_outgoing_glued_field
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
