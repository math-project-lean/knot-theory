import KnotHolonomy.ProofExecution20261113.OriginalScaledCoordinatesGiveActualLiftedSheets
import KnotHolonomy.Dots.Development.SphereIntegration.ArclengthSpatialCoordinates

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
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open private Raw Smooth from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private E Frame Frame.D Frame.op Frame.π Frame.smooth Frame.inv Covers from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Cap Cap.mk Cap.big Cap.small Cap.L Cap.u Cap.hu Cap.norm Cap.value from
  KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
open private Large Large.F Large.W Large.op Large.region from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private center back sm_center sm_back center_dist center_back active
  Lift Lift.mk Lift.D Lift.π Lift.points Lift.one_sheet Sheet Sheet.w
  Reads Admits from
  KnotHolonomy.ProofExecution20261113.OriginalScaledCoordinatesGiveActualLiftedSheets

open private Ambient N AxisAt AxisAt.a AxisAt.axis AxisAt.U AxisAt.V
  AxisAt.at_a AxisAt.to_q AxisAt.left AxisAt.right AxisAt.onto from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndAxisPairsGiveOneFiniteLiftCover

universe u

section

private theorem combine {I : Type} {T : Type u} [Fintype I] (P : I → T → Prop)
    (s : I → Prop) (h : ∀ i, s i → ∃ t, P i t) :
    ∃ z : Finset T, ∀ i, s i → ∃ t ∈ z, P i t := by
  classical
  let J := {i : I // s i}
  choose a ha using fun i : J => h i.val i.property
  refine ⟨Finset.univ.image a,fun i hi => ?_⟩
  let j : J := ⟨i,hi⟩
  exact ⟨a j,Finset.mem_image_of_mem _ (Finset.mem_univ j),ha j⟩

private theorem finite_neighborhoods {X Y : Type} {T : Type u} [TopologicalSpace X] [CompactSpace X]
    (f : Y → X) (s : Y → Prop) (P : T → Y → Prop)
    (h : ∀ x, ∃ Z : Finset T, ∀ᶠ u in 𝓝 x, ∀ y, f y = u → s y → ∃ t ∈ Z, P t y) :
    ∃ Z : Finset T, ∀ y, s y → ∃ t ∈ Z, P t y := by
  classical
  let V (Z : Finset T) : Set X := {u | ∀ y, f y = u → s y → ∃ t ∈ Z, P t y}
  have hc : univ ⊆ ⋃ Z, interior (V Z) := by
    intro x _
    obtain ⟨Z,hZ⟩ := h x
    exact mem_iUnion.mpr ⟨Z,mem_interior_iff_mem_nhds.mpr hZ⟩
  obtain ⟨C,hC⟩ := isCompact_univ.elim_finite_subcover (fun Z => interior (V Z))
    (fun _ => isOpen_interior) hc
  refine ⟨C.biUnion id,?_⟩
  intro y hy
  obtain ⟨Z,hZ⟩ := mem_iUnion.mp (hC (mem_univ (f y)))
  obtain ⟨hz,hz'⟩ := mem_iUnion.mp hZ
  have hx : f y ∈ V Z := interior_subset hz'
  obtain ⟨t,ht,hp⟩ := hx y rfl hy
  exact ⟨t,Finset.mem_biUnion.mpr ⟨Z,hz,ht⟩,hp⟩

private def Faces (D : Set E) :=
  ∃ S : Bool × Bool → Set E,
    (∀ k, IsOpen (S k) ∧ S k ⊆ D ∧ Admits D (S k)) ∧
    ∀ x ∈ D, ‖x‖ < 1/4 → ∃ k, x ∈ S k

private theorem ordinary_faces : Faces (Metric.ball (0 : E) 3) := by
  refine ⟨fun _ => Metric.ball 0 (1/4),?_,?_⟩
  · intro _
    exact ⟨Metric.isOpen_ball,Metric.ball_subset_ball (by norm_num),Or.inl
      ⟨Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)),
       Metric.closedBall_subset_ball (by norm_num)⟩⟩
  · intro x _ hx
    exact ⟨(false,false),by simpa using hx⟩

variable {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {P : Partition K I} {Γ : I → Type} [∀ i, Group (Γ i)]
    {H : ∀ i, Large ν ψ (J i) (Γ i)}

private def Provides (H : ∀ i, Large ν ψ (J i) (Γ i)) (i j : I) (q : UnitS3) :=
  ∃ A : Lift H i j, Faces (Lift.D A) ∧
    ∀ᶠ u in 𝓝 q, ∀ p : Complement K, p.val = u → ∃ z ∈ (Lift.D A), ‖z‖ < 1/4 ∧ (Lift.π A) z = p

private theorem local_sheets (h : ∀ k, IsPreconnected (active P H k))
    (i j : I) (q : UnitS3) (hg : Provides H i j q) :
    ∃ T : Finset (Sheet h), ∀ᶠ u in 𝓝 q, ∀ p : Complement K, p.val = u →
      p ∈ (Partition.U P i) ∩ (Partition.U P j) → ∃ s ∈ T, Reads s i j p := by
  obtain ⟨A,⟨S,hS,hcover⟩,hnear⟩ := hg
  obtain ⟨T,hT⟩ := combine (fun k (s : Sheet h) => ∀ z ∈ (Lift.points A) P (S k),
      Reads s i j ((Lift.π A) z)) (fun k => ((Lift.points A) P (S k)).Nonempty)
    (fun k => (Lift.one_sheet A) h (S k) (hS k).1 (hS k).2.1 (hS k).2.2)
  refine ⟨T,?_⟩
  filter_upwards [hnear] with u hu
  intro p hp hm
  obtain ⟨z,hz,hs,hp'⟩ := hu p hp
  obtain ⟨k,hk⟩ := hcover z hz hs
  have hmem : z ∈ (Lift.points A) P (S k) := ⟨hk,show (Lift.π A) z ∈ (Partition.U P i) ∩ (Partition.U P j) from hp'.symm ▸ hm⟩
  obtain ⟨s,hs,hg⟩ := hT k ⟨z,hmem⟩
  exact ⟨s,hs,by rw [← hp']; exact hg z hmem⟩

private theorem finite_sheets (h : ∀ k, IsPreconnected (active P H k))
    (hg : ∀ (i j : I) (q : UnitS3), q ∈ closure (Ambient (Partition.U P i)) →
      q ∈ closure (Ambient (Partition.U P j)) → Provides H i j q) :
    ∃ T : Finset (Sheet h), Covers (fun s : T => (Sheet.w s.val)) := by
  classical
  have hv (i j : I) : ∃ T : Finset (Sheet h), ∀ p ∈ (Partition.U P i) ∩ (Partition.U P j),
      ∃ s ∈ T, Reads s i j p := by
    refine finite_neighborhoods Subtype.val (fun p => p ∈ (Partition.U P i) ∩ (Partition.U P j))
      (fun s p => Reads s i j p) ?_
    intro q
    let W := closure (Ambient (Partition.U P i)) ∩ closure (Ambient (Partition.U P j))
    by_cases hq : q ∈ W
    · exact local_sheets h i j q (hg i j q hq.1 hq.2)
    have ho : IsOpen Wᶜ := (isClosed_closure.inter isClosed_closure).isOpen_compl
    refine ⟨∅,?_⟩
    filter_upwards [ho.mem_nhds hq] with u hu
    rintro p rfl hp
    exact (hu ⟨subset_closure (mem_image_of_mem _ hp.1),
      subset_closure (mem_image_of_mem _ hp.2)⟩).elim
  choose T hT using hv
  let Z := Finset.univ.biUnion (fun p : I × I => T p.1 p.2)
  refine ⟨Z,?_⟩
  intro i j p hi hj
  obtain ⟨s,hs,hr⟩ := hT i j p ⟨hi,hj⟩
  have hs' : s ∈ Z := Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hs⟩
  exact ⟨⟨s,hs'⟩,hr⟩

end

section

private theorem choose_radius {a : E} {P : E → Prop} (h : ∀ᶠ y in 𝓝 a, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : E) 3, P (center a r z) := by
  obtain ⟨s,hs,ht⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨s/4,by positivity,?_⟩
  intro z hz
  apply ht
  rw [center_dist a (show 0 < s / 4 by positivity)]
  rw [Metric.mem_ball,dist_zero_right] at hz
  nlinarith

variable {K : Representative} {B : Raw K} {U : Set (Complement K)}

/-- The left inverse relation controls all nearby inverse branches. -/
private theorem inverse_near (F : Frame U B) (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F))
    (x : E) (hx : x ∈ W) :
    ∃ s : Complement K → E, s ((Frame.π F) x) = x ∧
      ∀ᶠ q in 𝓝 ((Frame.π F) x), (Frame.π F) (s q) = q ∧ s q ∈ W ∧ Smooth s q := by
  obtain ⟨s,hs,hr,hl⟩ := (Frame.inv F) x (hWD hx)
  have he : s ((Frame.π F) x) = x := hl.eq_of_nhds
  have hc : Tendsto s (𝓝 ((Frame.π F) x)) (𝓝 x) := by
    simpa only [he] using hs.continuousAt.tendsto
  refine ⟨s,he,?_⟩
  filter_upwards [hr,hc.eventually (hW.mem_nhds hx : ∀ᶠ z in 𝓝 x, z ∈ W),
    hc.eventually hl.eventuallyEq_nhds] with q hq hw hq'
  change (Frame.π F) (s q) = q at hq
  refine ⟨hq,hw,?_⟩
  obtain ⟨t,ht,htr,htl⟩ := (Frame.inv F) _ (hWD hw)
  have hte : t ((Frame.π F) (s q)) = s q := htl.eq_of_nhds
  rw [hq] at ht htr hte
  have htc : Tendsto t (𝓝 q) (𝓝 (s q)) := by
    simpa only [hte] using ht.continuousAt.tendsto
  apply ht.congr_of_eventuallyEq
  filter_upwards [htr,htc.eventually hq'] with p hp hp'
  exact (congrArg s (show p = (Frame.π F) (t p) from hp.symm)).trans hp'

private theorem from_complement {p : Complement K} {P : Complement K → Prop}
    (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ u in 𝓝 (p.val : UnitS3), ∀ q : Complement K, q.val = u → P q := by
  have he : Topology.IsOpenEmbedding (Subtype.val : Complement K → UnitS3) :=
    (complement_isOpen K).isOpenEmbedding_subtypeVal
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp h
  filter_upwards [(he.isOpenMap V ho).mem_nhds (mem_image_of_mem _ hp)] with u hu
  intro q hq
  obtain ⟨x,hx,he⟩ := hu
  exact (Subtype.ext (he.trans hq.symm) : x = q) ▸ hV hx

private theorem ordinary_onto (F : Frame U B) (x : E) (hx : x ∈ (Frame.D F)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u in 𝓝 (((Frame.π F) x).val : UnitS3), ∀ p : Complement K, p.val = u →
      ∃ z ∈ Metric.ball (0 : E) 3, ‖z‖ < 1/4 ∧ (Frame.π F) (center x r z) = p := by
  apply from_complement (p := Frame.π F x)
  obtain ⟨s,hsx,hi⟩ := inverse_near F (Frame.D F) (Frame.op F) Subset.rfl x hx
  have hc : ContinuousAt (back x r ∘ s) ((Frame.π F) x) :=
    (sm_back _ _).continuous.continuousAt.comp hi.self_of_nhds.2.2.continuousAt
  have h0 : ‖(back x r ∘ s) ((Frame.π F) x)‖ < 1/4 := by simp [back,hsx]
  filter_upwards [hi,hc.norm.eventually (Iio_mem_nhds h0)] with p hp hb
  refine ⟨back x r (s p),?_,hb,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    have hb' : ‖back x r (s p)‖ < 1 / 4 := hb
    exact lt_trans hb' (by norm_num)
  · rw [center_back _ hr,hp.1]

variable {I : Type u}
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    {H : ∀ i, Large ν ψ (J i) (Γ i)}

private theorem ordinary (i j : I) (p : Complement K)
    (hi : p ∈ (Large.region (H i))) (hj : p ∈ (Large.region (H j))) :
    Provides H i j p.val := by
  obtain ⟨x,hx,rfl⟩ := hi
  obtain ⟨y,hy,he⟩ := hj
  obtain ⟨s,_,hs⟩ := inverse_near (Large.F (H j)) (Large.W (H j)) (Large.op (H j)) inter_subset_left y hy
  rw [he] at hs
  have hx' := (Frame.smooth (Large.F (H i))) x hx.1
  have hw : ∀ᶠ z in 𝓝 x, z ∈ Large.W (H i) := (Large.op (H i)).mem_nhds hx
  obtain ⟨r,hr,hprop⟩ := choose_radius (hw.and (hx'.continuousAt.eventually hs))
  let R := s ∘ (Frame.π (Large.F (H i))) ∘ center x r
  have hsm (z) (hz : z ∈ Metric.ball (0 : E) 3) : ContDiffAt ℝ ∞ R z := by
    obtain ⟨hl,_,_,ht⟩ := hprop z hz
    have hf := (Frame.smooth (Large.F (H i))) _ hl.1
    exact contMDiffAt_iff_contDiffAt.mp
      (ht.comp z (hf.comp z (sm_center x r).contMDiff.contMDiffAt))
  let A : Lift H i j := Lift.mk x r hr (Metric.ball 0 3) Metric.isOpen_ball R
    (fun _ hz => (hprop _ hz).1) (fun _ hz => (hprop _ hz).2.2.1) hsm
    (fun z hz => (hprop z hz).2.1)
  exact ⟨A,ordinary_faces,ordinary_onto (Large.F (H i)) x hx.1 hr⟩

end

section

private def punct := Metric.ball (0 : E) 3 ∩ {z | N z ≠ 0}

private theorem punct_open : IsOpen punct :=
  Metric.isOpen_ball.inter (isOpen_ne_fun N.continuous continuous_const)

private theorem N_center {a : E} (ha : N a = 0) (s : ℝ) (x : E) :
    N (center a s x) = s • N x := by
  change N (a + s • x) = s • N x
  rw [map_add,map_smul,ha,zero_add]

private theorem N_back {a : E} (ha : N a = 0) (s : ℝ) (x : E) :
    N (back a s x) = s⁻¹ • N x := by rw [back,map_smul,map_sub,ha,sub_zero]

private def poscap (k : Fin 3) : Cap :=
  Cap.mk (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp)
    (by
      intro z
      change z k ≤ ‖z‖
      exact (le_abs_self (z k)).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k))
    (by simp)

private def flip (a : Cap) : Cap :=
  Cap.mk (-Cap.L a) (-Cap.u a) (by rw [norm_neg,Cap.hu a])
    (by
      intro z
      change -(Cap.L a z) ≤ ‖z‖
      simpa only [map_neg,norm_neg] using Cap.norm a (-z))
    (by
      change -(Cap.L a (-Cap.u a)) = 1
      rw [map_neg,neg_neg,Cap.value a])

private def side (k : Bool × Bool) : Cap :=
  let c := poscap (if k.1 then 1 else 2)
  if k.2 then c else flip c

private theorem side_inside (k : Bool × Bool) (z : E)
    (hz : 0 < (Cap.L (side k)) z) : N z ≠ 0 := by
  intro h
  have h₁ : z 1 = 0 := congrArg (fun y : E2 => y 0) h
  have h₂ : z 2 = 0 := congrArg (fun y : E2 => y 1) h
  rcases k with ⟨b,c⟩
  cases b <;> cases c
  · change 0 < -z 2 at hz
    simp [h₂] at hz
  · change 0 < z 2 at hz
    simp [h₂] at hz
  · change 0 < -z 1 at hz
    simp [h₁] at hz
  · change 0 < z 1 at hz
    simp [h₁] at hz

private theorem some_side (z : E) (hz : N z ≠ 0) :
    ∃ k, 0 < (Cap.L (side k)) z := by
  by_contra! h
  have hp : z 1 ≤ 0 := h (true,true)
  have hn : -z 1 ≤ 0 := h (true,false)
  have hq : z 2 ≤ 0 := h (false,true)
  have hm : -z 2 ≤ 0 := h (false,false)
  apply hz
  apply PiLp.ext
  intro i
  fin_cases i
  · change z 1 = 0
    linarith
  · change z 2 = 0
    linarith

private theorem axis_faces : Faces punct := by
  refine ⟨fun k => (Cap.small (side k)),?_,?_⟩
  · intro k
    have hc : (Cap.big (side k)) ⊆ punct := by
      intro z hz
      exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hz.1,
        side_inside k z hz.2⟩
    refine ⟨?_,?_,Or.inr ⟨side k,Subset.rfl,hc⟩⟩
    · exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (Cap.L (side k)).continuous)
    · intro z hz
      exact hc ⟨lt_trans hz.1 (by norm_num),hz.2⟩
  · intro z hz hm
    obtain ⟨k,hk⟩ := some_side z hz.2
    exact ⟨k,hm,hk⟩

variable {K : Representative} {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ}

variable {I : Type u} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    {H : ∀ i, Large ν ψ (J i) (Γ i)}

private theorem axis (i j : I) (q : UnitS3) (T : UnitS3 → UnitS3)
    (L : AxisAt (H i) T q) (R : AxisAt (H j) T q) :
    Provides H i j q := by
  have ht : Tendsto (AxisAt.U L) (𝓝 (AxisAt.a L)) (𝓝 q) := by
    simpa only [(AxisAt.at_a L)] using (AxisAt.to_q L).tendsto
  obtain ⟨r,hr,hu⟩ := choose_radius ((AxisAt.left L).and (ht.eventually (AxisAt.right R)))
  let W := (AxisAt.V R) ∘ (AxisAt.U L) ∘ center (AxisAt.a L) r
  have hw (z) (hz : z ∈ punct) :
      center (AxisAt.a L) r z ∈ (Large.W (H i)) ∧ W z ∈ (Large.W (H j)) ∧ ContDiffAt ℝ ∞ W z ∧
      (Frame.π (Large.F (H j))) (W z) = (Frame.π (Large.F (H i))) (center (AxisAt.a L) r z) := by
    obtain ⟨h1,h2⟩ := hu z hz.1
    have hn : N (center (AxisAt.a L) r z) ≠ 0 := by
      rw [N_center (AxisAt.axis L)]
      exact smul_ne_zero hr.ne' hz.2
    obtain ⟨hm,hU,hn',hπ⟩ := h1 hn
    obtain ⟨hm',hV,hπ'⟩ := h2 hn'
    refine ⟨hm,hm',?_,Subtype.ext (hπ'.trans hπ.symm)⟩
    exact contMDiffAt_iff_contDiffAt.mp
      (hV.comp z (hU.comp z (sm_center (AxisAt.a L) r).contMDiff.contMDiffAt))
  let A : Lift H i j := Lift.mk (AxisAt.a L) r hr punct punct_open W
    (fun _ hz => (hw _ hz).1) (fun _ hz => (hw _ hz).2.1)
    (fun z hz => (hw z hz).2.2.1) (fun z hz => (hw z hz).2.2.2)
  refine ⟨A,axis_faces,?_⟩
  filter_upwards [(AxisAt.onto L) (r/4) (by positivity)] with u hu
  intro p hp
  obtain ⟨y,hy,hn,he⟩ := hu p hp
  have hsmall : ‖back (AxisAt.a L) r y‖ < 1/4 := by
    rw [back,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr]
    linarith
  refine ⟨back (AxisAt.a L) r y,⟨?_,?_⟩,hsmall,?_⟩
  · change back (AxisAt.a L) r y ∈ Metric.ball (0 : E) 3
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_trans hsmall (by norm_num)
  · change N (back (AxisAt.a L) r y) ≠ 0
    rw [N_back (AxisAt.axis L)]
    exact smul_ne_zero (inv_ne_zero hr.ne') hn
  · change (Frame.π (Large.F (H i))) (center (AxisAt.a L) r (back (AxisAt.a L) r y)) = p
    rw [center_back _ hr,he]

end

open private AxisAt.mk from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

theorem finite_cover_from_both_cases :
    ∀ {K : Representative} {I : Type u} [Fintype I] {ν : ℕ}
      {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
      {P : Partition K I} {Γ : I → Type} [∀ i, Group (Γ i)]
      {H : ∀ i, Large ν ψ (J i) (Γ i)}
      (h : ∀ k, IsPreconnected (active P H k)) (T : UnitS3 → UnitS3),
    (∀ (i j : I) (p : Complement K),
      p.val ∈ closure (Subtype.val '' Partition.U P i) →
      p.val ∈ closure (Subtype.val '' Partition.U P j) →
      p ∈ Large.region (H i) ∧ p ∈ Large.region (H j)) →
    let n : E →L[ℝ] E2 := (ContinuousLinearMap.snd ℝ ℝ E2).comp
      arclengthSpatialCoordinates.symm.toContinuousLinearMap;
    let axial := fun (i : I) (q : UnitS3) =>
      ∃ (a : E) (U : E → UnitS3) (V : UnitS3 → E),
        n a = 0 ∧ U a = q ∧ ContinuousAt U a ∧
        (∀ᶠ x in 𝓝 a, n x ≠ 0 → x ∈ Large.W (H i) ∧
          ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ U x ∧ U x ∉ range K ∧
          (Frame.π (Large.F (H i)) x).val = T (U x)) ∧
        (∀ᶠ p in 𝓝 q, p ∉ range K → V p ∈ Large.W (H i) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ,E) ∞ V p ∧ (Frame.π (Large.F (H i)) (V p)).val = T p) ∧
        ∀ s : ℝ, 0 < s → ∀ᶠ u in 𝓝 q, ∀ p : Complement K, p.val = u →
          ∃ y : E, ‖y - a‖ < s ∧ n y ≠ 0 ∧ Frame.π (Large.F (H i)) y = p;
    (∀ (i j : I) (q : UnitS3),
      q ∈ closure (Subtype.val '' Partition.U P i) →
      q ∈ closure (Subtype.val '' Partition.U P j) → q ∈ range K →
      axial i q ∧ axial j q) →
    ∃ V : Finset (Sheet h), Covers (fun s : V => Sheet.w s.val) := by
  intro K I fi ν ψ J P Γ gr H h T ho n axial ha
  apply finite_sheets h
  intro i j q hi hj
  by_cases hk : q ∈ range K
  · obtain ⟨⟨a,U,V,hn,he,hc,hl,hr,hs⟩,⟨b,X,Y,hn',he',hc',hl',hr',hs'⟩⟩ :=
      ha i j q hi hj hk
    exact axis i j q T (AxisAt.mk a hn U V he hc hl hr hs)
      (AxisAt.mk b hn' X Y he' hc' hl' hr' hs')
  · obtain ⟨hl,hr⟩ := ho i j ⟨q,hk⟩ hi hj
    exact ordinary i j (⟨q,hk⟩ : Complement K) hl hr

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I] {ν : ℕ}
      {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
      {P : Partition K I} {Γ : I → Type} [∀ i, Group (Γ i)]
      {H : ∀ i, Large ν ψ (J i) (Γ i)}
      (h : ∀ k, IsPreconnected (active P H k)) (T : UnitS3 → UnitS3),
    (∀ (i j : I) (p : Complement K),
      p.val ∈ closure (Subtype.val '' Partition.U P i) →
      p.val ∈ closure (Subtype.val '' Partition.U P j) →
      p ∈ Large.region (H i) ∧ p ∈ Large.region (H j)) →
    let n : E →L[ℝ] E2 := (ContinuousLinearMap.snd ℝ ℝ E2).comp
      arclengthSpatialCoordinates.symm.toContinuousLinearMap;
    let axial := fun (i : I) (q : UnitS3) =>
      ∃ (a : E) (U : E → UnitS3) (V : UnitS3 → E),
        n a = 0 ∧ U a = q ∧ ContinuousAt U a ∧
        (∀ᶠ x in 𝓝 a, n x ≠ 0 → x ∈ Large.W (H i) ∧
          ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ U x ∧ U x ∉ range K ∧
          (Frame.π (Large.F (H i)) x).val = T (U x)) ∧
        (∀ᶠ p in 𝓝 q, p ∉ range K → V p ∈ Large.W (H i) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ,E) ∞ V p ∧ (Frame.π (Large.F (H i)) (V p)).val = T p) ∧
        ∀ s : ℝ, 0 < s → ∀ᶠ u in 𝓝 q, ∀ p : Complement K, p.val = u →
          ∃ y : E, ‖y - a‖ < s ∧ n y ≠ 0 ∧ Frame.π (Large.F (H i)) y = p;
    (∀ (i j : I) (q : UnitS3),
      q ∈ closure (Subtype.val '' Partition.U P i) →
      q ∈ closure (Subtype.val '' Partition.U P j) → q ∈ range K →
      axial i q ∧ axial j q) →
    ∃ V : Finset (Sheet h), Covers (fun s : V => Sheet.w s.val) := finite_cover_from_both_cases.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndAxisPairsGiveOneFiniteLiftCover
