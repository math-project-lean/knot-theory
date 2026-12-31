import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.SharedGeometry
open private Smooth from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U Partition.isOpen from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private E Frame Frame.D Frame.op Frame.π Frame.smooth Frame.inv Frame.G Frame.unit
  Frame.gs Frame.deriv Window Window.i Window.j Window.W Window.π Window.L Window.R from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Full U K₁ Cap Cap.small Cap.big Room Room.D₀ localize from
  KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
open private readA μ from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private Forward vel from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private Large Large.F Large.W Large.region Large.op Large.C Large.nonneg Large.upper
  Large.c Large.projection Large.push from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private WindowData WindowData.C from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalScaledCoordinatesGiveActualLiftedSheets

universe u

section

private def center (a : E) (r : ℝ) (x : E) := a + r • x
private def back (a : E) (r : ℝ) (x : E) := r⁻¹ • (x - a)

private theorem sm_center (a : E) (r : ℝ) : ContDiff ℝ ∞ (center a r) :=
  by unfold center; fun_prop

private theorem sm_back (a : E) (r : ℝ) : ContDiff ℝ ∞ (back a r) :=
  by unfold back; fun_prop

private theorem back_center (a : E) {r : ℝ} (hr : 0 < r) (z : E) :
    back a r (center a r z) = z := by
  simp [center,back,smul_smul,hr.ne']

private theorem center_back (a : E) {r : ℝ} (hr : 0 < r) (x : E) :
    center a r (back a r x) = x := by
  rw [center,back,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_comm,sub_add_cancel]

private theorem center_deriv (a : E) (r : ℝ) (x v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (center a r) x v = r • v := by
  have hd : HasFDerivAt (center a r) (r • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul r).const_add a
  simp only [mfderiv_eq_fderiv,hd.fderiv]
  rfl

private theorem center_dist (a : E) {r : ℝ} (hr : 0 < r) (x : E) :
    dist (center a r x) a = r * ‖x‖ := by
  rw [dist_eq_norm,center,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]

private theorem center_image (a : E) {r : ℝ} (hr : 0 < r) :
    center a r ⁻¹' Metric.ball a r = U := by
  ext x
  rw [mem_preimage,Metric.mem_ball,center_dist a hr,Metric.mem_ball,dist_zero_right]
  constructor <;> intro h <;> nlinarith

private theorem center_jacobian (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ Measure.map (center a r) Full = ENNReal.ofReal c • Full := by
  let J := r • (LinearMap.id : E →ₗ[ℝ] E)
  have hJ : LinearMap.det J ≠ 0 := by
    unfold J
    rw [LinearMap.det_smul,LinearMap.det_id]
    positivity
  let c := |(LinearMap.det J)⁻¹|
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero hJ)
  have hlinear : Measure.map J Full = ENNReal.ofReal c • Full :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar Full hJ
  have hτ : MeasurePreserving (fun y : E => a + y) Full Full :=
    measurePreserving_add_left Full a
  have hm : Measurable J := J.continuous_of_finiteDimensional.measurable
  refine ⟨c,hc,?_⟩
  change Measure.map ((fun y : E => a + y) ∘ J) Full = _
  rw [← Measure.map_map hτ.measurable hm,hlinear,
    Measure.map_smul _ hτ.measurable.aemeasurable,hτ.map_eq]

private theorem center_measure (a : E) {r : ℝ} (hr : 0 < r) (D : Set E)
    (h : MapsTo (center a r) D U) :
    ∃ c : ℝ, 0 < c ∧ Measure.map (center a r) (Full.restrict D) ≤ ENNReal.ofReal c • (Full.restrict U) := by
  obtain ⟨c,hc,hm⟩ := center_jacobian a hr
  have hf := (sm_center a r).continuous.measurable
  have hl := Measure.map_mono
    (Measure.restrict_mono (μ := Full) (ν := Full) (show D ⊆ center a r ⁻¹' U from h) le_rfl) hf
  rw [← Measure.restrict_map hf Metric.isOpen_ball.measurableSet,hm,
    Measure.restrict_smul] at hl
  exact ⟨c,hc,hl⟩

private theorem center_exact (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ Measure.map (center a r) (Full.restrict U) = ENNReal.ofReal c •
      Full.restrict (Metric.ball a r) := by
  obtain ⟨c,hc,hm⟩ := center_jacobian a hr
  refine ⟨c,hc,?_⟩
  rw [← center_image a hr,← Measure.restrict_map (sm_center a r).continuous.measurable
    Metric.isOpen_ball.measurableSet,hm,Measure.restrict_smul]

variable {K : Representative} {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : SmoothConnection K}
    {Γ : Type} [Group Γ]

private theorem center_bound (H : Large ν ψ J Γ) (a : E) {r : ℝ} (hr : 0 < r) (D : Set E)
    (h : MapsTo (center a r) D (Large.W H)) :
    ∃ c : ℝ, Measure.map ((Frame.π (Large.F H)) ∘ center a r) (Full.restrict D) ≤
      ENNReal.ofReal c • μ K ν := by
  obtain ⟨c,hc,hm⟩ := center_measure a hr D (fun _ hx => (h hx).2)
  have hπ : AEMeasurable (Frame.π (Large.F H)) (ENNReal.ofReal c • (Full.restrict U)) :=
    (Large.projection H).mono_ac Measure.smul_absolutelyContinuous
  refine ⟨c * (Large.c H),?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable (hπ.mono_measure hm)
    (sm_center a r).continuous.measurable.aemeasurable]
  refine (Measure.map_mono_of_aemeasurable hm hπ).trans ?_
  rw [Measure.map_smul _ (Large.projection H),ENNReal.ofReal_mul hc.le,mul_smul]
  exact Measure.le_iff.mpr (fun s _ => by
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul_of_nonneg_left ((Large.push H) s) (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c))

private theorem center_speed (H : Large ν ψ J Γ) (a : E) {r : ℝ} (hr : 0 < r) (D : Set E)
    (h : MapsTo (center a r) D (Large.W H)) :
    Forward ν ((Frame.π (Large.F H)) ∘ center a r) D ((Large.C H) * r) := by
  intro x hx v
  obtain ⟨c,he,hc⟩ := (Large.upper H) _ (h hx) (r • v)
  refine ⟨c,?_,fun i => (hc i).trans_eq ?_⟩
  · unfold vel
    rw [mfderiv_comp _ (((Frame.smooth (Large.F H)) _ (h hx).1).mdifferentiableAt (by simp))
      ((sm_center a r).contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
    have hv := congrArg (fun u : E =>
      mfderiv 𝓘(ℝ,E) (𝓡 3) (Frame.π (Large.F H)) (center a r x) u) (center_deriv a r x v)
    exact hv.trans he
  · rw [norm_smul,Real.norm_of_nonneg hr.le,mul_assoc]

end

section

variable {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {P : Partition K I} {Γ : I → Type} [∀ i, Group (Γ i)]
    {H : ∀ i, Large ν ψ (J i) (Γ i)}

private def active (P : Partition K I) (H : ∀ i, Large ν ψ (J i) (Γ i)) (i : I) :=
  (Large.W (H i)) ∩ (Frame.π (Large.F (H i))) ⁻¹' Partition.U P i

private theorem active_open (i : I) : IsOpen (active P H i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((Large.op (H i)).mem_nhds hx.1)
    (((Frame.smooth (Large.F (H i))) x hx.1.1).continuousAt.preimage_mem_nhds
      ((Partition.isOpen P i).mem_nhds hx.2))

open private Frame.mk Window.mk from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Room.mk from
  KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
open private WindowData.mk from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

private def narrow (h : ∀ i, IsPreconnected (active P H i)) (i : I) :
    Frame (Partition.U P i) (readA ψ (J i)) :=
  Frame.mk (active P H i) (active_open i) (h i) (Frame.π (Large.F (H i)))
    (fun _ hx => hx.2)
    (fun x hx => Frame.smooth (Large.F (H i)) x hx.1.1)
    (fun x hx => Frame.inv (Large.F (H i)) x hx.1.1)
    (Frame.G (Large.F (H i)))
    (fun x hx => Frame.unit (Large.F (H i)) x hx.1.1)
    (fun x hx => Frame.gs (Large.F (H i)) x hx.1.1)
    (fun x hx => Frame.deriv (Large.F (H i)) x hx.1.1)

private structure Lift (H : ∀ i, Large ν ψ (J i) (Γ i)) (i j : I) where
  a : E
  r : ℝ
  pos : 0 < r
  D : Set E
  op : IsOpen D
  R : E → E
  left : MapsTo (center a r) D (Large.W (H i))
  right : MapsTo R D (Large.W (H j))
  smooth : ∀ x ∈ D, ContDiffAt ℝ ∞ R x
  same : ∀ x ∈ D, (Frame.π (Large.F (H j))) (R x) = (Frame.π (Large.F (H i))) (center a r x)

private structure Sheet (h : ∀ i, IsPreconnected (active P H i)) where
  w : Window (narrow h)
  d : Room w
  v : WindowData ν (fun k => (Large.region (H k))) w d

private def Reads {h : ∀ i, IsPreconnected (active P H i)} (s : Sheet h) (i j : I)
    (p : Complement K) := (Window.i s.w) = i ∧ (Window.j s.w) = j ∧ ∃ z ∈ (Window.W s.w), Window.π s.w z = p

private def Admits (D S : Set E) := S ⊆ K₁ ∧ K₁ ⊆ D ∨ ∃ a : Cap, S ⊆ (Cap.small a) ∧ (Cap.big a) ⊆ D

namespace Lift

variable {i j : I} (A : Lift H i j)

private abbrev «π» := (Frame.π (Large.F (H i))) ∘ center A.a A.r

omit [Fintype I] in
private theorem sm (x) (hx : x ∈ A.D) : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ A.π x :=
  ((Frame.smooth (Large.F (H i))) _ (A.left hx).1).comp _ (sm_center A.a A.r).contMDiff.contMDiffAt

omit [Fintype I] in
private theorem inv (x) (hx : x ∈ A.D) :
    ∃ s : Complement K → E, Smooth s (A.π x) ∧ s (A.π x) = x ∧
      A.π ∘ s =ᶠ[𝓝 (A.π x)] id := by
  obtain ⟨s,hs,hr,hl⟩ := (Frame.inv (Large.F (H i))) _ (A.left hx).1
  have he : s (A.π x) = center A.a A.r x := hl.eq_of_nhds
  refine ⟨back A.a A.r ∘ s,(sm_back _ _).contMDiff.contMDiffAt.comp _ hs,
    by rw [comp_apply,he,back_center _ A.pos],?_⟩
  filter_upwards [hr] with p hp
  simp only [Lift.π,comp_apply,center_back _ A.pos]
  exact hp

private def points (P : Partition K I) (S : Set E) :=
  S ∩ A.π ⁻¹' (Partition.U P i ∩ Partition.U P j)

private theorem op_points {S : Set E} (hS : IsOpen S) (hs : S ⊆ A.D) :
    IsOpen (A.points P S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (hS.mem_nhds hx.1)
    ((A.sm _ (hs hx.1)).continuousAt.preimage_mem_nhds
      (((Partition.isOpen P i).inter (Partition.isOpen P j)).mem_nhds hx.2))

private def window (h : ∀ k, IsPreconnected (active P H k)) (S : Set E)
    (hS : IsOpen S) (hs : S ⊆ A.D) (x : E) (hx : x ∈ A.points P S) :
    Window (narrow h) :=
  Window.mk i j (A.points P S) (A.op_points hS hs) x hx A.π
    (fun y hy => A.inv y (hs hy.1)) (center A.a A.r) A.R
    (fun _ hy => ⟨A.left (hs hy.1),hy.2.1⟩)
    (fun y hy => ⟨A.right (hs hy.1),by
      change Frame.π (Large.F (H j)) (A.R y) ∈ Partition.U P j
      rw [A.same y (hs hy.1)]
      exact hy.2.2⟩)
    (fun _ _ => (sm_center A.a A.r).contDiffAt)
    (fun z hz => A.smooth z (hs hz.1))
    (fun _ _ => rfl) (fun y hy => A.same y (hs hy.1))

private def room (h : ∀ k, IsPreconnected (active P H k)) (S : Set E)
    (hS : IsOpen S) (hs : S ⊆ A.D) (ha : Admits A.D S) (x : E) (hx : x ∈ A.points P S) :
    Room (A.window h S hS hs x hx) :=
  Room.mk A.D A.op (by
    rcases ha with ⟨h₁,h₂⟩ | ⟨a,h₁,h₂⟩
    · exact Or.inl ⟨fun _ hz => h₁ hz.1,h₂⟩
    · exact Or.inr ⟨a,fun _ hz => h₁ hz.1,h₂⟩) A.sm
    (localize (Large.F (H i)) A.D A.op A.π (center A.a A.r)
      (fun _ _ => (sm_center A.a A.r).continuous.continuousAt) (fun _ hz => (A.left hz).1)
      (fun _ _ => rfl))
    (localize (Large.F (H j)) A.D A.op A.π A.R
      (fun z hz => (A.smooth z hz).continuousAt) (fun _ hz => (A.right hz).1)
      A.same)

private theorem one_sheet_fields (h : ∀ k, IsPreconnected (active P H k)) (S : Set E)
    (hS : IsOpen S) (hs : S ⊆ A.D) (ha : Admits A.D S)
    (hx : (A.points P S).Nonempty) :
    ∃ s : Sheet h, Window.i s.w = i ∧ Window.j s.w = j ∧
      Window.W s.w = A.points P S ∧ Window.π s.w = A.π ∧
      Window.L s.w = center A.a A.r ∧ Window.R s.w = A.R ∧ Room.D₀ s.d = A.D ∧
      WindowData.C s.v = Large.C (H i) * A.r ∧
      ∀ z ∈ A.points P S, Reads s i j (A.π z) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨c,hc⟩ := center_bound (H i) A.a A.pos A.D A.left
  let w := A.window h S hS hs x hx
  let d := A.room h S hS hs ha x hx
  let v : WindowData ν (fun k => Large.region (H k)) w d :=
    WindowData.mk (fun _ hz => mem_image_of_mem _ (A.left hz))
      (fun z hz => ⟨A.R z,A.right hz,A.same _ hz⟩)
      (Large.C (H i) * A.r) (mul_nonneg (Large.nonneg (H i)) A.pos.le)
      (center_speed (H i) _ A.pos _ A.left) c hc
  exact ⟨⟨w,d,v⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => ⟨rfl,rfl,z,hz,rfl⟩⟩

private theorem one_sheet (h : ∀ k, IsPreconnected (active P H k)) (S : Set E)
    (hS : IsOpen S) (hs : S ⊆ A.D) (ha : Admits A.D S)
    (hx : (A.points P S).Nonempty) :
    ∃ s : Sheet h, ∀ z ∈ A.points P S, Reads s i j (A.π z) := by
  obtain ⟨s,_,_,_,_,_,_,_,_,hr⟩ := A.one_sheet_fields h S hS hs ha hx
  exact ⟨s,hr⟩

end Lift

end

theorem scaled_sheet_control :
    ∀ {K : Representative} {I : Type u} [Fintype I] {ν : ℕ}
      {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
      {Γ : I → Type} [∀ i, Group (Γ i)] (P : Partition K I)
      (H : ∀ k, Large ν ψ (J k) (Γ k)),
    let T := fun k => Large.W (H k) ∩ Frame.π (Large.F (H k)) ⁻¹' Partition.U P k
    (∀ k, IsPreconnected (T k)) →
    ∀ (i j : I) (a : E) (r : ℝ), 0 < r → ∀ (D : Set E), IsOpen D → ∀ R : E → E,
    let L := fun z : E => a + r • z
    let p := Frame.π (Large.F (H i)) ∘ L
    MapsTo L D (Large.W (H i)) → MapsTo R D (Large.W (H j)) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ R z) →
    (∀ z ∈ D, Frame.π (Large.F (H j)) (R z) = p z) →
    ∀ S : Set E, IsOpen S → S ⊆ D →
    (S ⊆ K₁ ∧ K₁ ⊆ D ∨ ∃ b : Cap, S ⊆ Cap.small b ∧ Cap.big b ⊆ D) →
    let W := S ∩ p ⁻¹' (Partition.U P i ∩ Partition.U P j)
    W.Nonempty →
    (∃ c : ℝ, 0 < c ∧ Measure.map L (Full.restrict D) ≤ ENNReal.ofReal c • Full.restrict U) ∧
    (∃ c : ℝ, 0 < c ∧ Measure.map L (Full.restrict U) =
      ENNReal.ofReal c • Full.restrict (Metric.ball a r)) ∧
    Forward ν p D (Large.C (H i) * r) ∧
    ∃ F : ∀ k, Frame (Partition.U P k) (readA ψ (J k)),
      (∀ k, Frame.D (F k) = T k ∧ Frame.π (F k) = Frame.π (Large.F (H k)) ∧
        Frame.G (F k) = Frame.G (Large.F (H k))) ∧
      ∃ (w : Window F) (d : Room w) (v : WindowData ν (fun k => Large.region (H k)) w d),
        Window.i w = i ∧ Window.j w = j ∧ Window.W w = W ∧ Window.π w = p ∧
        Window.L w = L ∧ Window.R w = R ∧ Room.D₀ d = D ∧
        WindowData.C v = Large.C (H i) * r ∧
        ∀ z ∈ W, Window.i w = i ∧ Window.j w = j ∧ ∃ y ∈ Window.W w, Window.π w y = p z := by
  intro K I _ ν ψ J Γ _ P H T h i j a r hr D hD R L p hl hr' hs he S hS hsub ha W hx
  let A : Lift H i j := ⟨a,r,hr,D,hD,R,hl,hr',hs,he⟩
  have hT : ∀ k, IsPreconnected (active P H k) := h
  obtain ⟨s,hi,hj,hw,hp,hL,hR,hd,hc,hread⟩ :=
    A.one_sheet_fields hT S hS hsub ha hx
  exact ⟨center_measure a hr D (fun _ hz => (hl hz).2),center_exact a hr,
    center_speed (H i) a hr D hl,narrow hT,fun _ => ⟨rfl,rfl,rfl⟩,
    s.w,s.d,s.v,hi,hj,hw,hp,hL,hR,hd,hc,hread⟩

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I] {ν : ℕ}
      {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
      {Γ : I → Type} [∀ i, Group (Γ i)] (P : Partition K I)
      (H : ∀ k, Large ν ψ (J k) (Γ k)),
    let T := fun k => Large.W (H k) ∩ Frame.π (Large.F (H k)) ⁻¹' Partition.U P k
    (∀ k, IsPreconnected (T k)) →
    ∀ (i j : I) (a : E) (r : ℝ), 0 < r → ∀ (D : Set E), IsOpen D → ∀ R : E → E,
    let L := fun z : E => a + r • z
    let p := Frame.π (Large.F (H i)) ∘ L
    MapsTo L D (Large.W (H i)) → MapsTo R D (Large.W (H j)) →
    (∀ z ∈ D, ContDiffAt ℝ ∞ R z) →
    (∀ z ∈ D, Frame.π (Large.F (H j)) (R z) = p z) →
    ∀ S : Set E, IsOpen S → S ⊆ D →
    (S ⊆ K₁ ∧ K₁ ⊆ D ∨ ∃ b : Cap, S ⊆ Cap.small b ∧ Cap.big b ⊆ D) →
    let W := S ∩ p ⁻¹' (Partition.U P i ∩ Partition.U P j)
    W.Nonempty →
    (∃ c : ℝ, 0 < c ∧ Measure.map L (Full.restrict D) ≤ ENNReal.ofReal c • Full.restrict U) ∧
    (∃ c : ℝ, 0 < c ∧ Measure.map L (Full.restrict U) =
      ENNReal.ofReal c • Full.restrict (Metric.ball a r)) ∧
    Forward ν p D (Large.C (H i) * r) ∧
    ∃ F : ∀ k, Frame (Partition.U P k) (readA ψ (J k)),
      (∀ k, Frame.D (F k) = T k ∧ Frame.π (F k) = Frame.π (Large.F (H k)) ∧
        Frame.G (F k) = Frame.G (Large.F (H k))) ∧
      ∃ (w : Window F) (d : Room w) (v : WindowData ν (fun k => Large.region (H k)) w d),
        Window.i w = i ∧ Window.j w = j ∧ Window.W w = W ∧ Window.π w = p ∧
        Window.L w = L ∧ Window.R w = R ∧ Room.D₀ d = D ∧
        WindowData.C v = Large.C (H i) * r ∧
        ∀ z ∈ W, Window.i w = i ∧ Window.j w = j ∧ ∃ y ∈ Window.W w, Window.π w y = p z := scaled_sheet_control.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScaledCoordinatesGiveActualLiftedSheets
