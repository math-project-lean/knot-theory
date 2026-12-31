import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
import KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
open Set Function Filter TopologicalSpace MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open private openRestrictedOriginal from KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay
open private localOriginalQuot from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
open _root_.Topology Manifold
open scoped _root_.Topology MeasureTheory Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
universe u

def OriginalRegularInput {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Set S.Configuration) (point : ↥X) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let μ : Measure P := S.measure
  let E := S.bundle
  let g := S.metricData.metric
  let m := S.order
  let Dref := S.nativeAdjoint
  let Aref := S.reference
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
  ∃ (Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m))
    (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m ∧
    (Y : Set _) = ASDLinearization.TargetSet E S.adjoint S.atlas g μ Aref Dref m ∧
    ∃ (F : Ah → Y) (L : Ah →L[ℝ] Y),
      ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F L 0 ∧
      Function.Surjective L ∧ Module.finrank ℝ L.ker = 1 ∧
      let Coulomb := fun a : Ah => (WithLp.ofLp (L a).val).1 = 0
      ∃ (incl : Ah → S.Configuration) (U₀ : Set Ah) (ret : Ah → Ah),
        Continuous incl ∧ incl 0 = point.val ∧ IsOpen U₀ ∧ (0 : Ah) ∈ U₀ ∧
        (∀ a ∈ U₀, F a = 0 ↔ Coulomb a ∧ incl a ∈ X) ∧
        ContinuousOn ret U₀ ∧
        (∀ a ∈ U₀, incl a ∈ X → Coulomb (ret a) ∧
          S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) ∧
        (∀ a ∈ U₀, ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
          ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
            ∀ b ∈ N, ∃ c : Ah, c ∈ U₀ ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ S.Equivalent b.val (incl c)) ∧
        (∀ a ∈ U₀, ∀ b ∈ U₀, Coulomb a → incl a ∈ X → Coulomb b → incl b ∈ X →
          ∀ g : S.Gauge, inter g (incl a) (incl b) → a = b)

private theorem regularSplit {A Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : A →L[ℝ] Y) (hs : Surjective L) (hd : Module.finrank ℝ L.ker = 1) :
    ∃ (κ : A →L[ℝ] ℝ) (T : A ≃L[ℝ] (ℝ × Y)), T.toContinuousLinearMap = κ.prod L := by
  obtain ⟨v,hv,hgen⟩ := finrank_eq_one_iff'.mp hd
  have vn : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hv (Subtype.ext h))
  obtain ⟨κ,_,hk⟩ := exists_dual_vector ℝ v.val vn
  change κ v.val = ‖v.val‖ at hk
  let D := κ.prod L
  have hker : D.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    change (κ a, L a) = ((0 : ℝ),(0 : Y)) at ha
    obtain ⟨hκ,hL⟩ := Prod.mk.inj ha
    obtain ⟨r,hr⟩ := hgen ⟨a,hL⟩
    have hr' : r • v.val = a := congrArg Subtype.val hr
    rw [← hr',map_smul,hk,smul_eq_mul] at hκ
    have he := (mul_eq_zero.mp hκ).resolve_right vn
    rw [← hr',he,zero_smul]
    exact Submodule.zero_mem _
  have hrange : D.range = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨t,y⟩ _
    obtain ⟨a,ha⟩ := hs y
    have hz : L v.val = 0 := v.property
    refine ⟨((t - κ a) / ‖v.val‖) • v.val + a,?_⟩
    change (κ (((t - κ a) / ‖v.val‖) • v.val + a), L (((t - κ a) / ‖v.val‖) • v.val + a)) = (t,y)
    rw [map_add,map_smul,hk,smul_eq_mul,div_mul_cancel₀ _ vn,sub_add_cancel,
      map_add,map_smul,hz,smul_zero,zero_add,ha]
  exact ⟨κ,ContinuousLinearEquiv.ofBijective D hker hrange,rfl⟩

private theorem ordinaryZeros {A Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : A → Y) (L : A →L[ℝ] Y)
    (hF : ContDiffAt ℝ 1 F 0) (hD : HasFDerivAt F L 0)
    (hs : Surjective L) (hd : Module.finrank ℝ L.ker = 1)
    (U₀ : Set A) (ho : IsOpen U₀) (hz : 0 ∈ U₀) :
    ∃ (V : Set A) (D : Set ℝ) (κ : A →L[ℝ] ℝ) (ξ : ℝ → A),
      IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ IsOpen D ∧ ContinuousOn ξ D ∧
      (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
      (∀ t ∈ D, ξ t ∈ V ∧ F (ξ t) = 0 ∧ κ (ξ t) = t) := by
  obtain ⟨κ,T,hT⟩ := regularSplit L hs hd
  let Γ := fun a => (κ a, F a)
  have hΓ : ContDiffAt ℝ 1 Γ 0 := κ.contDiff.contDiffAt.prodMk hF
  have hder : HasFDerivAt Γ T.toContinuousLinearMap 0 := by
    rw [hT]
    exact κ.hasFDerivAt.prodMk hD
  let E := hΓ.toOpenPartialHomeomorph Γ (f' := T) hder one_ne_zero
  have he : (0 : A) ∈ E.source :=
    hΓ.mem_toOpenPartialHomeomorph_source (f' := T) hder one_ne_zero
  let V := U₀ ∩ E.source
  have hv : IsOpen V := ho.inter E.open_source
  let f : ℝ → ℝ × Y := fun t => (t,0)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  let ξ := fun t => E.symm (f t)
  let R := f ⁻¹' E.target
  have hr : IsOpen R := E.open_target.preimage hf
  have hc : ContinuousOn ξ R := E.continuousOn_symm.comp hf.continuousOn
    (show MapsTo f R E.target from fun _ h => h)
  let D := R ∩ ξ ⁻¹' V
  refine ⟨V,D,κ,ξ,hv,⟨hz,he⟩,inter_subset_left,hc.isOpen_inter_preimage hr hv,
    hc.mono inter_subset_left,?_,?_⟩
  · intro a ha hfa
    have hEq : E a = f (κ a) := Prod.ext rfl hfa
    have hx : ξ (κ a) = a := (congrArg E.symm hEq.symm).trans (E.left_inv ha.2)
    exact ⟨⟨show f (κ a) ∈ E.target by rw [← hEq]; exact E.map_source ha.2,show ξ (κ a) ∈ V by rwa [hx]⟩,hx⟩
  · intro t ht
    have hEq : (κ (ξ t), F (ξ t)) = (t,(0 : Y)) := E.right_inv ht.1
    exact ⟨ht.2,congrArg Prod.snd hEq,congrArg Prod.fst hEq⟩

private theorem realChartOfSlice {M A : Type*}
    [TopologicalSpace M] [TopologicalSpace A]
    (m : M) (W : Set M) (ho : IsOpen W) (hm : m ∈ W)
    (e : ↥W ≃ₜ Quot (@Eq A))
    (D : Set ℝ) (hd : IsOpen D) (k : A → ℝ) (j : ↥D → A)
    (hk : Continuous k) (hj : Continuous j) (hkd : ∀ a, k a ∈ D)
    (hkj : ∀ t, k (j t) = t.val) (hjk : ∀ a, j ⟨k a, hkd a⟩ = a) :
    ∃ r : OpenPartialHomeomorph M ℝ, m ∈ r.source := by
  let q := Quot.mk (@Eq A)
  have he : Equivalence (@Eq A) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have qi : Injective q := fun _ _ h => he.eqvGen_iff.mp (Quot.eqvGen_exact h)
  have eqe : IsHomeomorph q :=
    isHomeomorph_iff_isQuotientMap_injective.mpr ⟨isQuotientMap_quot_mk,qi⟩
  let f : ↥W ≃ₜ A := e.trans (eqe.homeomorph q).symm
  let g : A ≃ₜ ↥D :=
    { toFun := fun a => ⟨k a, hkd a⟩
      invFun := j
      left_inv := hjk
      right_inv := fun t => Subtype.ext (hkj t)
      continuous_toFun := hk.subtype_mk _
      continuous_invFun := hj }
  let c : ↥W → ℝ := Subtype.val ∘ (f.trans g)
  have hc : IsOpenEmbedding c := hd.isOpenEmbedding_subtypeVal.comp (f.trans g).isOpenEmbedding
  letI : Nonempty ↥W := ⟨⟨m,hm⟩⟩
  let p := hc.toOpenPartialHomeomorph c
  refine ⟨p.lift_openEmbedding ho.isOpenEmbedding_subtypeVal, ?_⟩
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨⟨m,hm⟩,?_,rfl⟩
  exact Set.mem_univ _

private theorem actualSliceChart {B A Y : Type*} [TopologicalSpace B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (X : Set B) (r : B → B → Prop) (he : Equivalence r)
    (hq : IsOpenMap (Quot.mk (fun a b : ↥X => r a.val b.val)))
    (point : ↥X) (F : A → Y) (L : A →L[ℝ] Y) (h0 : F 0 = 0)
    (hf : ContDiffAt ℝ 1 F 0) (hder : HasFDerivAt F L 0)
    (hs : Surjective L) (hd : Module.finrank ℝ L.ker = 1)
    (Coulomb : A → Prop) (incl : A → B) (U₀ : Set A) (ret : A → A)
    (hi : Continuous incl) (hbase : incl 0 = point.val)
    (ho : IsOpen U₀) (hz : 0 ∈ U₀)
    (hsol : ∀ a ∈ U₀, F a = 0 ↔ Coulomb a ∧ incl a ∈ X)
    (hr : ContinuousOn ret U₀)
    (hfix : ∀ a ∈ U₀, incl a ∈ X → Coulomb (ret a) ∧ incl (ret a) ∈ X ∧
      r (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a))
    (hnear : ∀ a ∈ U₀, ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
      ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
        ∀ b ∈ N, ∃ c : A, c ∈ U₀ ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ r b.val (incl c))
    (hfull : ∀ a ∈ U₀, ∀ b ∈ U₀, Coulomb a → incl a ∈ X → Coulomb b → incl b ∈ X →
      r (incl a) (incl b) → a = b) :
    ∃ e : OpenPartialHomeomorph (Quot (fun a b : ↥X => r a.val b.val)) ℝ,
      Quot.mk (fun a b : ↥X => r a.val b.val) point ∈ e.source := by
  obtain ⟨V,D,κ,ξ,hvo,hv0,hvsub,hdOpen,hξ,hleft,hright⟩ :=
    ordinaryZeros F L hf hder hs hd U₀ ho hz
  let W := V ∩ ret ⁻¹' V
  have hw : IsOpen W := (hr.mono hvsub).isOpen_inter_preimage hvo hvo
  let U := {a : A | a ∈ W ∧ incl a ∈ X}
  have hus : U ⊆ U₀ := fun _ h => hvsub h.1.1
  have hpres (a : A) (ha : a ∈ V) (hfa : F a = 0) :
      a ∈ U ∧ Coulomb a ∧ incl a ∈ X := by
    obtain ⟨hco,hx⟩ := (hsol a (hvsub ha)).mp hfa
    have hret := (hfix a (hvsub ha) hx).2.2.2 hco
    exact ⟨⟨⟨ha,show ret a ∈ V by rwa [hret]⟩,hx⟩,hco,hx⟩
  have hu0 : 0 ∈ U := (hpres _ hv0 h0).1
  have hm : MapsTo ret U U := by
    intro a ha
    have hv : ret a ∈ V := ha.1.2
    obtain ⟨hco,hx,_⟩ := hfix a (hus ha) ha.2
    have hid := (hfix (ret a) (hvsub hv) hx).2.2.2 hco
    exact ⟨⟨hv,show ret (ret a) ∈ V by rwa [hid]⟩,hx⟩
  have hnear' : ∀ a ∈ U, ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
      ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
        ∀ b ∈ N, ∃ c : A, c ∈ U ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ r b.val (incl c) := by
    intro a ha hx d hpos
    obtain ⟨b,hb,hsub⟩ := Metric.isOpen_iff.mp hw a ha.1
    obtain ⟨N,hN,hNa,hN'⟩ := hnear a (hus ha) hx (min d b) (lt_min hpos hb)
    refine ⟨N,hN,hNa,?_⟩
    intro y hy
    obtain ⟨v,_,hvv,hxv,heq⟩ := hN' y hy
    have hv : v ∈ Metric.ball a b := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (lt_min_iff.mp hvv).2
    exact ⟨v,⟨hsub hv,hxv⟩,(lt_min_iff.mp hvv).1,hxv,heq⟩
  let Slice := {a : A // a ∈ U ∧ Coulomb a ∧ incl a ∈ X}
  have hOrbit (a b : Slice) : r (incl a.val) (incl b.val) ↔ a = b := by
    refine ⟨fun h => Subtype.ext (hfull a.val (hus a.property.1) b.val
      (hus b.property.1) a.property.2.1 a.property.2.2 b.property.2.1 b.property.2.2 h),?_⟩
    rintro rfl
    exact he.refl _
  obtain ⟨Z,hZ,hmem,e,_⟩ :=
    localOriginalQuot (fun b : B => b ∈ X) r he point incl Coulomb U ret
      (@Eq Slice) hq hi hbase hu0 (hr.mono hus) hm (fun a ha => hfix a (hus ha)) hnear' hOrbit
  let k : Slice → ℝ := fun a => κ a.val
  let j : ↥D → Slice := fun t => ⟨ξ t.val,hpres _ (hright _ t.property).1 (hright _ t.property).2.1⟩
  have hk (a : Slice) : k a ∈ D ∧ ξ (k a) = a.val := hleft a.val a.property.1.1.1
    ((hsol _ (hus a.property.1)).mpr a.property.2)
  exact realChartOfSlice _ Z hZ hmem e D hdOpen k j (κ.continuous.comp continuous_subtype_val)
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hξ) _)
    (fun a => (hk a).1) (fun t => (hright _ t.property).2.2)
    (fun a => Subtype.ext (hk a).2)

private theorem originalRepresentativeChart
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Set S.Configuration)
    (hsat : ∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) (he : Equivalence S.Equivalent)
    (hQ : IsOpenMap (Quot.mk (fun a b : ↥X => S.Equivalent a.val b.val)))
    (point : ↥X) (hd : OriginalRegularInput S X point) :
    ∃ e : OpenPartialHomeomorph (Quot (fun a b : ↥X => S.Equivalent a.val b.val)) ℝ,
      Quot.mk (fun a b : ↥X => S.Equivalent a.val b.val) point ∈ e.source := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let μ : Measure P := S.measure
  let E := S.bundle
  let g := S.metricData.metric
  let m := S.order
  let Dref := S.nativeAdjoint
  let Aref := S.reference
  obtain ⟨Ah,Y,hAh,hY,F,L,hF,hDer,hSurj,hDim,incl,U₀,ret,hi,h0,ho,hz,hsol,hr,hfix,hnear,hfull⟩ := hd
  have hAclosed : IsClosed (Ah : Set (ASDLinearization.SourceSpace μ m)) := by
    rw [hAh]
    exact isClosed_closure
  have hYclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace μ m)) := by
    rw [hY]
    exact isClosed_closure
  letI : CompleteSpace ↥Ah := completeSpace_coe_iff_isComplete.mpr hAclosed.isComplete
  letI : CompleteSpace ↥Y := completeSpace_coe_iff_isComplete.mpr hYclosed.isComplete
  let Coulomb := fun a : Ah => (WithLp.ofLp (L a).val).1 = 0
  have hF0 : F 0 = 0 := (hsol _ hz).mpr ⟨by dsimp only [Coulomb]; rw [map_zero] <;> rfl,by rw [h0]; exact point.property⟩
  refine actualSliceChart X S.Equivalent he hQ point F L hF0 hF hDer hSurj hDim
    Coulomb incl U₀ ret hi h0 ho hz hsol hr ?_ hnear ?_
  · intro a ha hx
    obtain ⟨hco,hg,hf⟩ := hfix a ha hx
    exact ⟨hco,hsat _ hx _ hg,hg,hf⟩
  · rintro a ha b hb hca hxa hcb hxb ⟨g,hg⟩
    exact hfull a ha b hb hca hxa hcb hxb g hg

theorem the_same_ordinary_coulomb_slices_supply_every_actual_real_chart :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → Measured S →
    ∀ (X : Set S.Configuration),
    (∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) →
    let R := fun a b : ↥X => S.Equivalent a.val b.val
    let q : ↥X → Quot R := Quot.mk R
    ∀ (base : ↥X),
    (∀ m : {m : Quot R // m ≠ q base},
      ∃ b : ↥X, q b = m.val ∧ OriginalRegularInput S X b) →
    T2Space (Quot R) ∧
    ∃ h : {m : Quot R // m ≠ q base} → OpenPartialHomeomorph (Quot R) ℝ,
      ∀ m : {m : Quot R // m ≠ q base},
        m.val ∈ (h m).source ∧ q base ∉ (h m).source := by
  classical
  intro K disk ν omega S hGeom hM X hsat R q base hData
  obtain ⟨hDom,_,_,_,_,_,hAll⟩ :=
    the_same_original_gauge_graph_separates_every_restricted_quotient S hGeom hM
  have hQ : IsOpenMap q :=
    openRestrictedOriginal S hGeom hDom.gauge_action hDom.original_orbits X hsat
  letI : T2Space (Quot R) := hAll X
  have hPoint (m : {m : Quot R // m ≠ q base}) :
      ∃ e : OpenPartialHomeomorph (Quot R) ℝ,
        m.val ∈ e.source ∧ q base ∉ e.source := by
    obtain ⟨b,hb,hd⟩ := hData m
    obtain ⟨e,he⟩ :=
      originalRepresentativeChart S X hsat hDom.original_orbits hQ b hd
    have hopen : IsOpen ({q base}ᶜ : Set (Quot R)) := isClosed_singleton.isOpen_compl
    refine ⟨e.restrOpen _ hopen, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hb ▸ he, m.property⟩
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact fun h => h.2 rfl
  exact ⟨hAll X, fun m => (hPoint m).choose, fun m => (hPoint m).choose_spec⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
