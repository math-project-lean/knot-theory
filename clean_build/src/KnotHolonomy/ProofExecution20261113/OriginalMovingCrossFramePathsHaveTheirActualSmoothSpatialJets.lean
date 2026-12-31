import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
import KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
open OriginalCompactBodyAffineAtomFirstJet
open OriginalSignedNativeTransportDuhamel
open scoped unitInterval
open OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
open private rawColumn from KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
open private actualNormTransition_pointwise_smooth from KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private complementFrameDomain complementFrameDomain_open from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private realStar from KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev Base4 := Model 4
private abbrev Joint := Base4 × ℝ

/-- The one grid is chosen at the center only. It covers the actual time
coordinate of Q, not a ray through the spatial center. -/
private theorem grid {ι : Type*} (O : ι → Set ℝ) (ho : ∀ i, IsOpen (O i))
    (hc : ∀ t, ∃ i, t ∈ O i)
    (F : ℝ → Prop) (h0 : F 0)
    (step : ∀ s d : ℝ, ∀ i, (∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Icc (0:ℝ) 1 ∩ O i) →
      F s → F (s+d)) : F 1 := by
  classical
  have hcover : Icc (0:ℝ) 1 ⊆ ⋃ i, O i := fun t _ => mem_iUnion.mpr (hc t)
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric (c := O) isCompact_Icc ho hcover
  obtain ⟨N,hN⟩ := exists_nat_gt δ⁻¹
  have hNpos : 0 < (N:ℝ) := (inv_pos.mpr hδ).trans hN
  let d := (N:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hNpos
  have hsmall : d < δ := (inv_lt_comm₀ hNpos hδ).2 hN
  have hend : (N:ℝ)*d = 1 := mul_inv_cancel₀ hNpos.ne'
  have h (k : ℕ) (hk : k ≤ N) : F ((k:ℝ)*d) := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul] using h0
    | succ k ih =>
      have hleft : 0 ≤ (k:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd.le
      have hright : (k:ℝ)*d + d ≤ 1 := by
        have hl : ((k+1:ℕ):ℝ) ≤ N := by exact_mod_cast hk
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
          (mul_le_mul_of_nonneg_right hl hd.le).trans_eq hend
      have hs : (k:ℝ)*d ∈ Icc (0:ℝ) 1 := ⟨hleft,by linarith⟩
      obtain ⟨i,hi⟩ := hLeb _ hs
      rw [Nat.cast_succ,add_mul,one_mul]
      apply step _ _ i _ (ih (Nat.le_of_succ_le hk))
      intro t ht
      have hdt := mul_nonneg hd.le ht.1
      have hdt' := mul_le_of_le_one_right hd.le ht.2
      refine ⟨⟨add_nonneg hleft hdt,by linarith⟩,hi ?_⟩
      rw [Metric.mem_ball, Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hdt]
      exact hdt'.trans_lt hsmall
  simpa only [hend] using h N le_rfl

private theorem smoothProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Matrix2} {p : E} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => f x * g x) p :=
  (matrixLeftMultiplication.contDiff.contDiffAt.comp p hf).clm_apply hg

/-- Bounded linear restriction of a path to a closed subsegment.
The factor d belongs to the coefficient, preserving the ODE sign. -/
private def pullCLM (τ : C(I,I)) : MatrixTimePath →L[ℝ] MatrixTimePath :=
  LinearMap.mkContinuous
    (show MatrixTimePath →ₗ[ℝ] MatrixTimePath from {
      toFun := fun B => B.comp τ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }) 1
    (fun B => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg B)).mpr fun t => B.norm_coe_le_norm (τ t))

private theorem markedEnd (Y : Set ℝ) (P : ℝ → Matrix2) (B : ℝ → Matrix2)
    (hP : ∀ t ∈ Y, P t ∈ SU2 ∧ HasDerivWithinAt P (-(B t * P t)) Y t)
    (s d : ℝ) (hI : ∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Y)
    (F : MatrixTimePath) (hF : ∀ t, F t ∈ su2)
    (hE : ∀ t : I, F t = d • B (s+d*(t:ℝ))) :
    P (s+d) = (nonflatMatrixHolonomy F hF : Matrix2) * P s := by
  have hs : s ∈ Y := by simpa using hI 0 (by norm_num)
  let A : SU2 := ⟨P s, (hP s hs).1⟩
  let α := fun t : ℝ => s+d*t
  let R := star (P s)
  have hR : P s * R = 1 := congrArg (fun x : SU2 => (x:Matrix2)) (mul_inv_cancel A)
  have hL : R * P s = 1 := congrArg (fun x : SU2 => (x:Matrix2)) (inv_mul_cancel A)
  let Z := fun t => P (α t) * R
  have hZ : Z 0 = 1 := by simp only [Z,α,mul_zero,add_zero,hR]
  have hV : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt Z (-(matrixTimeExtend F t * Z t)) (Icc (0:ℝ) 1) t := by
    intro t ht
    have ha : HasDerivWithinAt α d (Icc (0:ℝ) 1) t := by
      simpa only [id_eq,mul_one] using!
        (((hasDerivAt_id t).const_mul d).const_add s).hasDerivWithinAt (s := Icc (0:ℝ) 1)
    have hβ := (hP _ (hI t ht)).2.scomp t ha (show MapsTo α (Icc (0:ℝ) 1) Y from hI)
    have hk : HasDerivWithinAt (fun _ : ℝ => R) 0 (Icc (0:ℝ) 1) t :=
      (hasDerivAt_const t R).hasDerivWithinAt
    apply (matrix_hasDerivWithinAt_mul hβ hk).congr_deriv
    have he : matrixTimeExtend F t = d • B (α t) :=
      (matrixTimeExtend_coe F (⟨t,ht⟩ : I)).trans (hE ⟨t,ht⟩)
    rw [he]
    change (d • (-(B (α t) * P (α t)))) * R + P (α t) * 0 =
      -((d • B (α t)) * (P (α t) * R))
    rw [mul_zero,add_zero,smul_neg,neg_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc]
  have he := nonflatMatrixTransport_unique F hF Z hZ hV (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  change P (s+d) = nonflatMatrixTransport F hF 1 * P s
  rw [← he]
  simp only [Z,α,mul_one,mul_assoc,hL]

private theorem affinePath
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (u₀ : ASDAdjoint.CovariantTensor S.bundle 1)
    (V : Set Base4) (W : Set Joint) (Q : Joint → PhysicalPoint S)
    (a i : NativePatch S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    IsOpen V → IsOpen W → V ×ˢ Icc (0:ℝ) 1 ⊆ W →
    ContMDiffOn 𝓘(ℝ, Joint) (𝓡 4) ∞ Q W →
    (∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))) →
    ∀ (x₀ : Base4), NativeAffineTransport S A u₀ (fun t => Q (x₀,t)) a →
    ∃ B : Joint → MatrixTimePath, ContDiffOn ℝ ∞ B (V ×ˢ Set.univ) ∧
      (∀ y t, B y t ∈ su2) ∧
      ∀ x (L : NativeAffineTransport S A u₀ (fun t => Q (x,t)) a) (r : ℝ) (t : I),
        Q (x,t.val) ∈ active S.bundle i →
        B (x,r) t = coeff S.bundle (L.conn r) (fun s => Q (x,s)) i t.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hV hW hVW hQ hc x₀ L₀
  have chart (C : ASDConfiguration.SmoothSU2Connection S.bundle) :
      ∃ B : Base4 → MatrixTimePath, ContDiffOn ℝ ∞ B V ∧
        (∀ x t, B x t ∈ su2) ∧
        ∀ x (t : I), B x t = coeff S.bundle C (fun s => Q (x,s)) i t.val := by
    have hc0 := original_normalized_cut_column_smooth S.bundle i.center i.outer i.smoothOuter i.supportOuter
    obtain ⟨hl,hf,_⟩ :=
      the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
        S.bundle i.center i.outer i.inner C hc0 i.smoothInner i.supportInner
    let M := plateauMatrix S.bundle i.center i.outer i.inner C
    have hv := B2853NativeMovingLoops.the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters
      (G := S.completion) M hl hf V W Q hc hV hW hVW hQ
    exact ⟨fun x => curveCoefficientPath (𝓡 4) M hf (fun s => Q (x,s)) (hc x),
      hv.1,fun _ _ => hl _ _,fun _ _ => rfl⟩
  obtain ⟨B₀,h₀,l₀,e₀⟩ := chart A
  obtain ⟨B₁,h₁,l₁,e₁⟩ := chart (L₀.conn 1)
  refine ⟨fun y => B₀ y.1 + y.2 • (B₁ y.1 - B₀ y.1),?_,?_,?_⟩
  · have hp : MapsTo (Prod.fst : Joint → Base4) (V ×ˢ Set.univ) V := fun _ hx => hx.1
    have hp₀ := h₀.comp contDiff_fst.contDiffOn hp
    have hp₁ := h₁.comp contDiff_fst.contDiffOn hp
    exact hp₀.add (contDiff_snd.contDiffOn.smul (hp₁.sub hp₀))
  · intro y t
    exact su2.add_mem (l₀ _ _) (su2.smul_mem _ (su2.sub_mem (l₁ _ _) (l₀ _ _)))
  · intro x L r t ht
    change B₀ x t + r • (B₁ x t - B₀ x t) = _
    rw [e₀,e₁]
    let v := realCurveTangent (𝓡 4) (fun s => Q (x,s)) t.val
    have hp := rawColumn S A (physicalLine S u₀) L.conn L.native i r (Q (x,t.val)) v ht
    have hq := rawColumn S A (physicalLine S u₀) L₀.conn L₀.native i 1 (Q (x,t.val)) v ht
    rw [one_smul] at hq
    let M := plateauMatrix S.bundle i.center i.outer i.inner
    change M A _ v + r • (M (L₀.conn 1) _ v - M A _ v) = M (L.conn r) _ v
    rw [hp,hq,add_sub_cancel_left]

private theorem tube {V : Set Base4} {W : Set Joint} {Q : Joint → PhysicalPoint S}
    (hW : IsOpen W) (hVW : V ×ˢ Icc (0:ℝ) 1 ⊆ W) (hQ : ContinuousOn Q W)
    (i : NativePatch S.bundle) (hi : IsOpen (active S.bundle i)) (x : Base4) (hx : x ∈ V)
    (s d : ℝ) (ht : ∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Icc (0:ℝ) 1 ∧
      Q (x,s+d*t) ∈ active S.bundle i) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, Q (y,s+d*t) ∈ active S.bundle i := by
  let f := fun p : Joint => (p.1,s+d*p.2)
  let T := W ∩ Q ⁻¹' active S.bundle i
  have ho : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hw := hW.mem_nhds hv.1
    exact inter_mem hw ((hQ.continuousAt hw).preimage_mem_nhds (hi.mem_nhds hv.2))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hsub : ({x} : Set Base4) ×ˢ Icc (0:ℝ) 1 ⊆ f ⁻¹' T := by
    rintro ⟨z,t⟩ ⟨hz,hz'⟩
    have : z = x := hz
    subst z
    exact ⟨hVW ⟨hx,(ht t hz').1⟩,(ht t hz').2⟩
  obtain ⟨U,_,hu,_,hxU,hI,hT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hf) hsub
  filter_upwards [hu.mem_nhds (hxU (mem_singleton _))] with y hy
  intro t ht'
  exact (hT (show (y,t) ∈ U ×ˢ _ from ⟨hy,hI ht'⟩)).2

private theorem propagate (V : Set Base4) (hV : IsOpen V)
    (P : Base4 → ℝ → ℝ → Matrix2)
    (x : Base4) (hx : x ∈ V) (r s d : ℝ)
    (B : Joint → MatrixTimePath) (hs : ContDiffOn ℝ ∞ B (V ×ˢ Set.univ))
    (hl : ∀ y t, B y t ∈ su2)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Icc (0:ℝ) 1)
    (hO : ∀ᶠ y in 𝓝 x, ∀ v : ℝ, ∃ Y : Set ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Y) ∧
      ∀ t ∈ Y, P y v t ∈ SU2 ∧ HasDerivWithinAt (P y v)
        (-(matrixTimeExtend (B (y,v)) t * P y v t)) Y t)
    (hp : ContDiffAt ℝ ∞ (fun y : Joint => P y.1 y.2 s) (x,r)) :
    ContDiffAt ℝ ∞ (fun y : Joint => P y.1 y.2 (s+d)) (x,r) := by
  let τ : C(I,I) := ⟨fun t => ⟨s+d*t.val,hI _ t.property⟩,by fun_prop⟩
  let F := fun y => d • pullCLM τ (B y)
  have hF : ∀ y t, F y t ∈ su2 := fun y t => su2.smul_mem d (hl y (τ t))
  have hv : (x,r) ∈ V ×ˢ (Set.univ : Set ℝ) := ⟨hx,mem_univ _⟩
  have hB := (hs _ hv).contDiffAt ((hV.prod isOpen_univ).mem_nhds hv)
  have hd : ContDiffAt ℝ ∞ F (x,r) :=
    (contDiffAt_const (c := d)).smul ((pullCLM τ).contDiff.contDiffAt.comp (x,r) hB)
  apply (smoothProd (nonflatMatrixHolonomy_contDiffAt F hF hd) hp).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt (x := (x,r))).eventually hO] with y hy
  obtain ⟨Y,hY,ho⟩ := hy y.2
  apply markedEnd Y (P y.1 y.2) (matrixTimeExtend (B y)) ho s d hY (F y) (hF y)
  intro t
  exact congrArg (fun M : Matrix2 => d • M) (matrixTimeExtend_coe (B y) (τ t)).symm

def ExpectedJointActiveEndpointB3065 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ)) (Q : Model 4 × ℝ → PhysicalPoint S),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ Q W →
      (∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))) →
    ∀ (a b : NativePatch S.bundle),
      (∀ x ∈ V, Q (x,0) ∈ active S.bundle a ∧ Q (x,1) ∈ active S.bundle b) →
    ∀ (P : Model 4 → ℝ → NativePatch S.bundle → ℝ → Matrix2),
      (∀ x ∈ V, ∃ L : NativeAffineTransport S A u₀ (fun t => Q (x,t)) a,
        ∀ r i t, P x r i t = (L.P r i t : Matrix2)) →
    ∀ x ∈ V, ∀ r : ℝ,
      ContDiffAt ℝ ∞ (fun y : Model 4 × ℝ => P y.1 y.2 b 1) (x,r)

theorem the_original_active_segments_propagate_joint_smoothness_to_the_same_endpoint :
    ExpectedJointActiveEndpointB3065.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu V W Q hV hW hVW hQ hc a b hab P hP x hx r
  obtain ⟨L₀,_⟩ := hP x hx
  let E := S.bundle
  let γ := fun (y : Base4) t => Q (y,t)
  have hw := hQ.continuousOn
  obtain ⟨cover,openP,_⟩ :=
    the_original_smooth_path_has_its_actual_normalized_transition_equation E A (γ x) (hc x)
  let G := fun (t : ℝ) i => ContDiffAt ℝ ∞ (fun y : Joint => P y.1 y.2 i t) (x,r)
  have rotate (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i j : NativePatch E)
      (hi : γ x t ∈ active E i) (hj : γ x t ∈ active E j) (h : G t i) : G t j := by
    let f := fun y : Joint => (y.1,t)
    have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk contDiff_const
    have htW : f (x,r) ∈ W := hVW ⟨hx,ht⟩
    have hg := ((hQ _ htW).contMDiffAt (hW.mem_nhds htW)).comp (x,r)
      hf.contMDiff.contMDiffAt
    have hd : γ x t ∈ complementFrameDomain E i.center ∩ complementFrameDomain E j.center :=
      ⟨hi.1.1,hj.1.1⟩
    have hm := ((actualNormTransition_pointwise_smooth E i.center j.center) (γ x t) hd).contMDiffAt
      (((complementFrameDomain_open E i.center).inter
        (complementFrameDomain_open E j.center)).mem_nhds hd)
    have hm' : ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (actualNormTransition E i.center j.center)
        ((Q ∘ f) (x,r)) := hm
    have hg' : ContMDiffAt 𝓘(ℝ,Joint) (𝓡 4) ∞ (Q ∘ f) (x,r) := hg
    have hmQ := hm'.comp (x,r) hg'
    have hsm : ContDiffAt ℝ ∞ (fun y : Joint => actualNormTransition E i.center j.center
        (γ y.1 t)) (x,r) := hmQ.contDiffAt
    apply (smoothProd hsm h).congr_of_eventuallyEq
    have he := hg.continuousAt.eventually (((openP i).1.inter (openP j).1).mem_nhds
      (show γ x t ∈ active E i ∩ active E j from ⟨hi,hj⟩))
    filter_upwards [he, (continuous_fst.continuousAt (x := (x,r))).eventually
      (hV.mem_nhds hx)] with y hy hyV
    obtain ⟨L,hL⟩ := hP y.1 hyV
    change P y.1 y.2 j t = _ * P y.1 y.2 i t
    rw [hL,hL]
    exact congrArg (fun M : SU2 => (M : Matrix2))
      (L.overlap y.2 i j t ⟨ht,hy.1⟩ ⟨ht,hy.2⟩)
  let good := fun t => ∀ i, γ x t ∈ active E i → G t i
  have init : good 0 := by
    intro i hi
    apply rotate 0 (by norm_num) a i (hab x hx).1 hi
    apply (contDiffAt_const (c := (1:Matrix2))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt (x := (x,r))).eventually
      (hV.mem_nhds hx)] with y hy
    obtain ⟨L,hL⟩ := hP y.1 hy
    rw [hL,L.start]
    rfl
  have step (s d : ℝ) (i : NativePatch E)
      (ht : ∀ t ∈ Icc (0:ℝ) 1, s+d*t ∈ Icc (0:ℝ) 1 ∩ (γ x ⁻¹' active E i))
      (h : good s) : good (s+d) := by
    have hs : s ∈ Icc (0:ℝ) 1 ∩ (γ x ⁻¹' active E i) := by
      simpa only [mul_zero,add_zero] using ht 0 (by norm_num)
    have he : s+d ∈ Icc (0:ℝ) 1 ∩ (γ x ⁻¹' active E i) := by
      simpa only [mul_one] using ht 1 (by norm_num)
    intro j hj
    apply rotate (s+d) he.1 i j he.2 hj
    obtain ⟨B,hB,hl,hactual⟩ := affinePath S A u₀ V W Q a i hV hW hVW hQ hc x L₀
    have hnear := tube S (Q := Q) hW hVW hw i (openP i).1 x hx s d ht
    apply propagate V hV (fun y v => P y v i) x hx r s d B hB hl (fun t h' => (ht t h').1) _ (h i hs.2)
    filter_upwards [hnear,hV.mem_nhds hx] with y hy hyV
    intro v
    obtain ⟨L,hL⟩ := hP y hyV
    refine ⟨activeTime E (γ y) i, fun t ht' => ⟨(ht t ht').1,hy t ht'⟩,?_⟩
    intro t ht'
    have eq : P y v i = fun z => (L.P v i z : Matrix2) := funext (hL v i)
    have heq : matrixTimeExtend (B (y,v)) t = coeff E (L.conn v) (γ y) i t :=
      (matrixTimeExtend_coe _ (⟨t,ht'.1⟩ : I)).trans (hactual y L v ⟨t,ht'.1⟩ ht'.2)
    rw [heq,eq]
    exact ⟨(L.P v i t).property,L.ode v i t ht'⟩
  have hg := grid (fun i => γ x ⁻¹' active E i)
    (fun i => (openP i).1.preimage (hc x).continuous) (fun t => cover (γ x t)) good init step
  exact hg b (hab x hx).2

private theorem spatialJet {V : Set Base4} (hV : IsOpen V) (h : Joint → Matrix2)
    (hs : ContDiffOn ℝ ∞ h (V ×ˢ Set.univ)) (D : Base4 → Matrix2)
    (hd : ∀ x ∈ V, HasDerivAt (fun r => h (x,r)) (D x) 0) :
    ContDiffOn ℝ ∞ D V ∧ ContDiffOn ℝ ∞ (fun x => D x * star (h (x,0))) V := by
  let z := fun x : Base4 => (x,(0:ℝ))
  have hz : ContDiff ℝ ∞ z := contDiff_id.prodMk contDiff_const
  have hm : MapsTo z V (V ×ˢ Set.univ) := fun _ hx => ⟨hx,mem_univ _⟩
  have ho : IsOpen (V ×ˢ (Set.univ : Set ℝ)) := hV.prod isOpen_univ
  have h' := hs.fderiv_of_isOpen (m := ∞) ho (by simp)
  have he : ContDiffOn ℝ ∞ D V := by
    have hsm : ContDiffOn ℝ ∞ (fun x => fderiv ℝ h (z x) ((0:Base4),(1:ℝ))) V :=
      (h'.comp hz.contDiffOn hm).clm_apply contDiffOn_const
    apply hsm.congr
    intro x hx
    have hf := ((hs _ (hm hx)).contDiffAt (ho.mem_nhds (hm hx))).differentiableAt (by simp)
    have hg : HasDerivAt (fun r : ℝ => (x,r)) ((0:Base4),(1:ℝ)) 0 :=
      (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' 0)
    exact (hd x hx).unique (hf.hasFDerivAt.comp_hasDerivAt 0 hg)
  refine ⟨he,?_⟩
  intro x hx
  have hp := (hs.comp hz.contDiffOn hm x hx).contDiffAt (hV.mem_nhds hx)
  exact (smoothProd ((he x hx).contDiffAt (hV.mem_nhds hx))
    (realStar.contDiff.contDiffAt.comp x hp)).contDiffWithinAt

def ExpectedSmoothSpatialDuhamelB3065 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ)) (Q : Model 4 × ℝ → PhysicalPoint S),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ Q W →
      (∀ x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q (x,t))) →
    ∀ (a b : NativePatch S.bundle),
      (∀ x ∈ V, Q (x,0) ∈ active S.bundle a ∧ Q (x,1) ∈ active S.bundle b) →
    ∃ (h : Model 4 × ℝ → Matrix2) (D : Model 4 → Matrix2),
      ContDiffOn ℝ ∞ h (V ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ D V ∧
      ContDiffOn ℝ ∞ (fun x => D x * star (h (x,0))) V ∧
      ∀ x ∈ V, ∃ L : NativeAffineTransport S A u₀ (fun t => Q (x,t)) a,
        (∀ r, h (x,r) = (L.P r b 1 : Matrix2)) ∧
        D x = -(h (x,0) * (∫ s in (0:ℝ)..1, matrixTimeExtend L.U s)) ∧
        HasDerivAt (fun r => h (x,r)) (D x) 0 ∧
        HasDerivAt (fun r => h (x,r) * star (h (x,0))) (D x * star (h (x,0))) 0

theorem the_original_moving_endpoint_and_its_right_translated_duhamel_jet_are_smooth :
    ExpectedSmoothSpatialDuhamelB3065.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu V W Q hV hW hVW hQ hc a b hab
  choose L hL using fun x (hx : x ∈ V) =>
    the_original_cross_frame_endpoints_have_the_same_signed_duhamel_derivative
      S A u₀ hu (fun s => Q (x,s)) (hc x) a (hab x hx).1
  let P := fun x r i t => if hx : x ∈ V then ((L x hx).P r i t : Matrix2) else (1 : Matrix2)
  have hp (x) (hx : x ∈ V) (r i t) : P x r i t = ((L x hx).P r i t : Matrix2) := by
    simp only [P,dif_pos hx]
  have hjoint := the_original_active_segments_propagate_joint_smoothness_to_the_same_endpoint
    S A u₀ hu V W Q hV hW hVW hQ hc a b hab P (fun x hx => ⟨L x hx,hp x hx⟩)
  let h : Joint → Matrix2 := fun y => P y.1 y.2 b 1
  let D := fun x => if hx : x ∈ V then
    -(h (x,0) * (∫ s in (0:ℝ)..1, matrixTimeExtend (L x hx).U s)) else 0
  have hs : ContDiffOn ℝ ∞ h (V ×ˢ Set.univ) :=
    fun y hy => (hjoint y.1 hy.1 y.2).contDiffWithinAt
  have hr (x) (hx : x ∈ V) :
      D x = -(h (x,0) * (∫ s in (0:ℝ)..1, matrixTimeExtend (L x hx).U s)) ∧
      HasDerivAt (fun r => h (x,r)) (D x) 0 ∧
      HasDerivAt (fun r => h (x,r) * star (h (x,0))) (D x * star (h (x,0))) 0 := by
    have hv := (hL x hx).2 b (hab x hx).2
    simp only [D,dif_pos hx,h,hp x hx]
    exact ⟨True.intro,hv.1,hv.2.1⟩
  obtain ⟨hd,hds⟩ := spatialJet hV h hs D (fun x hx => (hr x hx).2.1)
  exact ⟨h,D,hs,hd,hds,fun x hx => ⟨L x hx,fun r => hp x hx r b 1,hr x hx⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
