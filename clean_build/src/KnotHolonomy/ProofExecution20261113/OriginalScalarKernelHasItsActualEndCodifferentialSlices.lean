import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelHasItsActualSignedEndSlices
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
open OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationGradientBochnerBridge

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarKernelHasItsActualEndCodifferentialSlices

universe u

private theorem finite_lp_coe {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) (v : ι → Lp E 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, v i) x = ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact hx
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with x hx hs
    change (v i + ∑ j ∈ s, v j) x = v i x + (∑ j ∈ s, v j) x at hx
    exact hx.trans (congrArg (v i x + ·) hs)

private theorem nested_sum {Q ι : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {μ : Measure Q} (s : Finset ι)
    {v : ι → Lp (Lp ℝ 2 μ) 2 m} {f : ι → ℝ × Q → ℝ}
    (h : ∀ i, ∀ᵐ t ∂m, ∀ᵐ q ∂μ, v i t q = f i (t,q)) :
    ∀ᵐ t ∂m, ∀ᵐ q ∂μ, (∑ i ∈ s, v i) t q = ∑ i ∈ s, f i (t,q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := Lp ℝ 2 μ) (p := 2) (μ := m)] with t ht
    change (0 : Lp (Lp ℝ 2 μ) 2 m) t = 0 at ht
    rw [ht]
    exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j),h i,ih] with t ht hti hts
    change (v i + ∑ j ∈ s, v j) t = v i t + (∑ j ∈ s, v j) t at ht
    rw [ht]
    filter_upwards [Lp.coeFn_add (v i t) ((∑ j ∈ s, v j) t), hti,hts] with q hq hqi hqs
    change (v i t + (∑ j ∈ s, v j) t) q = v i t q + (∑ j ∈ s, v j) t q at hq
    rw [hq,hqi,hqs]

private theorem nested_neg {Q : Type*} [MeasurableSpace Q] {m : Measure ℝ} {μ : Measure Q}
    {a : Lp (Lp ℝ 2 μ) 2 m} {f : ℝ × Q → ℝ}
    (h : ∀ᵐ t ∂m, ∀ᵐ q ∂μ, a t q = f (t,q)) :
    ∀ᵐ t ∂m, ∀ᵐ q ∂μ, (-a) t q = -f (t,q) := by
  filter_upwards [Lp.coeFn_neg a,h] with t ht ht'
  change (-a) t = -(a t) at ht
  rw [ht]
  filter_upwards [Lp.coeFn_neg (a t),ht'] with q hn hq
  change (-(a t)) q = -(a t q) at hn
  rw [hn,hq]

private theorem nested_sub {Q : Type*} [MeasurableSpace Q] {m : Measure ℝ} {μ : Measure Q}
    {a b : Lp (Lp ℝ 2 μ) 2 m} {f g : ℝ × Q → ℝ}
    (ha : ∀ᵐ t ∂m, ∀ᵐ q ∂μ, a t q = f (t,q))
    (hb : ∀ᵐ t ∂m, ∀ᵐ q ∂μ, b t q = g (t,q)) :
    ∀ᵐ t ∂m, ∀ᵐ q ∂μ, (a-b) t q = f (t,q) - g (t,q) := by
  filter_upwards [Lp.coeFn_sub a b,ha,hb] with t ht hta htb
  change (a-b) t = a t - b t at ht
  rw [ht]
  filter_upwards [Lp.coeFn_sub (a t) (b t),hta,htb] with q hq hqa hqb
  change (a t - b t) q = a t q - b t q at hq
  rw [hq,hqa,hqb]

private theorem nested_ext {Q : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {μ : Measure Q} {a b : Lp (Lp ℝ 2 μ) 2 m}
    (h : ∀ᵐ t ∂m, ∀ᵐ q ∂μ, a t q = b t q) : a = b := by
  apply Lp.ext
  filter_upwards [h] with t ht
  exact Lp.ext ht

private theorem sliced_end_majorant {Q P V : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    [NormedAddCommGroup V] {m : Measure ℝ} {η : Measure Q} [SFinite η]
    {μ : Measure P} {U : Set P} {j : ℝ × Q → P}
    (hj : MeasurePreserving j (m.prod η) (μ.restrict U))
    (p : Lp ℝ 2 (m.prod η)) (a : Lp (Lp ℝ 2 η) 2 m) (u : Lp V 2 μ)
    (ha : ∀ᵐ t ∂m, ∀ᵐ q ∂η, a t q = p (t,q))
    (h : ∀ᵐ t ∂m, ∀ᵐ q ∂η, ‖p (t,q)‖ ≤ ‖u (j (t,q))‖) :
    ‖a‖ₑ ≤ ‖u‖ₑ := by
  let ur := (Lp.memLp u).restrict U
  let up := ur.comp_measurePreserving hj
  let U' : Lp V 2 (m.prod η) := up.toLp (u ∘ j)
  have hu : U' =ᵐ[m.prod η] u ∘ j := up.coeFn_toLp
  have hb : ∀ᵐ t ∂m, ∀ᵐ q ∂η, ‖p (t,q)‖ ≤ ‖U' (t,q)‖ := by
    filter_upwards [h,Measure.ae_ae_of_ae_prod hu] with t ht htu
    filter_upwards [ht,htu] with q hq hqu
    exact hqu.symm ▸ hq
  have hm : MeasurableSet {z : ℝ × Q | ‖p z‖ ≤ ‖U' z‖} :=
    measurableSet_le (Lp.stronglyMeasurable p).norm.measurable
      (Lp.stronglyMeasurable U').norm.measurable
  have hp : ∀ᵐ z ∂m.prod η, ‖p z‖ ≤ ‖u (j z)‖ := by
    filter_upwards [(Measure.ae_prod_iff_ae_ae hm).mpr hb,hu] with z hz hzu
    change ‖p z‖ ≤ ‖U' z‖ at hz
    change U' z = u (j z) at hzu
    rw [← hzu]
    exact hz
  have hzero : ∀ᵐ t ∂m, (fun q => (0 : Lp (Lp ℝ 2 η) 2 m) t q) =ᵐ[η] fun _ => 0 := by
    filter_upwards [Lp.coeFn_zero (E := Lp ℝ 2 η) (p := 2) (μ := m)] with t ht
    change (0 : Lp (Lp ℝ 2 η) 2 m) t = 0 at ht
    rw [ht]
    exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := η)
  have hNorm := same_measured_spatial_slice_rows_preserve_their_product_l2_distance
    (Lp.memLp p) (MemLp.zero : MemLp (fun _ : ℝ × Q => (0 : ℝ)) 2 (m.prod η)) a 0 ha hzero
  simp only [Pi.zero_apply, sub_zero] at hNorm
  calc
    ‖a‖ₑ = eLpNorm p 2 (m.prod η) := hNorm
    _ ≤ eLpNorm (u ∘ j) 2 (m.prod η) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable p) hp
    _ = eLpNorm u 2 (μ.restrict U) := eLpNorm_comp_measurePreserving ur.aestronglyMeasurable hj
    _ ≤ eLpNorm u 2 μ := eLpNorm_mono_measure u Measure.restrict_le_self
    _ = ‖u‖ₑ := by rw [Lp.enorm_def]



private theorem transported_actual_physical_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let tensor := fun q => (β q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ tensor →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
        (q : P) (_hq : ASDGeometry.endPoint G side p hp = q)
        (f : Fin 4 → TangentSpace (𝓡 4) q),
        (∀ i : Fin 4,
          let Kb := ASDGeometry.endKnot (K := K) side
          let b := ASDGeometry.endBoundaryPoint G side p hp
          let spatial := fun l : Fin 3 =>
            mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
              (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l)
          let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
            Fin.cons (0,ASDGeometry.endTimeSign side) (fun l => (spatial l,0))
          HEq (f i) (ASDGeometry.endVector G side p hp (v i))) →
        let J := fun i j k : Fin 4 =>
          CovariantSobolev.jetAt ℝ g Dref tensor 1 q ![f i,f j,f k]
        let E := fun i j k : Fin 4 =>
          CovariantSobolev.jetAt ℝ g Dref tensor 1 q ![e q i,e q j,e q k]
        let δJ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
        let δpref := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
        let Y := fun j i : Fin 3 => J j.succ 0 i.succ
        let R : Fin 3 → ℝ := ![Y 1 2-Y 2 1,Y 2 0-Y 0 2,Y 0 1-Y 1 0]
        let D := -(∑ i : Fin 3, Y i i)
        (∀ i : Fin 4, δJ i = ∑ j : Fin 4, g.tensor q (f i) (e q j) * δpref j) ∧
        (∀ i : Fin 4, ‖δJ i‖ ≤ ‖(WithLp.toLp 2 δpref : EuclideanSpace ℝ (Fin 4))‖) ∧
        δJ 0 = -D ∧ ∀ i : Fin 3, δJ i.succ = -(J 0 0 i.succ - R i) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref e β tensor hSmooth hSelf side p ht hp q hq f hF
  subst q
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
    Fin.cons (0,ASDGeometry.endTimeSign side) (fun l =>
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
        (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l),0))
  have hf : f = fun i => ASDGeometry.endVector G side p hp (v i) :=
    funext fun i => eq_of_heq (hF i)
  subst f
  have hM :=
    (OriginalScalarActualSignedEndCodifferential.the_same_actual_signed_end_jet_has_its_stock_codifferential S hG side p ht hp).2 β hSmooth hSelf
  exact ⟨hM.1,hM.2.2.1,hM.2.2.2.1,hM.2.2.2.2⟩

private theorem stock_sample_pull {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    {m : Measure ℝ} {η : Measure Q} [SFinite η] {μ : Measure P}
    {U : Set P} {j : ℝ × Q → P}
    (hj : MeasurePreserving j (m.prod η) (μ.restrict U))
    (a : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (raw : P → EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    (ha : a =ᵐ[μ] raw)
    (hd : ∀ᵐ q ∂μ, ∀ i : Fin 4, d q i = -(∑ k : Fin 4, a q (k,k,i))) :
    ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      d (j (t,b)) = (WithLp.toLp 2
        (fun i : Fin 4 => -(∑ k : Fin 4, raw (j (t,b)) (k,k,i))) : EuclideanSpace ℝ (Fin 4)) := by
  have he : ∀ᵐ q ∂μ, d q = (WithLp.toLp 2
      (fun i : Fin 4 => -(∑ k : Fin 4, raw q (k,k,i))) : EuclideanSpace ℝ (Fin 4)) := by
    filter_upwards [ha,hd] with q hq hq'
    ext i
    rw [hq' i,hq]
  exact Measure.ae_ae_of_ae_prod (hj.quasiMeasurePreserving.ae (ae_restrict_of_ae (s := U) he))

private def contractRows {H : Type*} [AddCommGroup H] (r : Fin 4 → Fin 4 → Fin 4 → H)
    (i : Fin 4) : H := -(∑ j : Fin 4, r j j i)

private def divRows {H : Type*} [AddCommGroup H] (r : Fin 4 → Fin 4 → Fin 4 → H) : H :=
  -(∑ j : Fin 3, r j.succ 0 j.succ)

private def curlRows {H : Type*} [AddCommGroup H] (r : Fin 4 → Fin 4 → Fin 4 → H) :
    Fin 3 → H :=
  ![r (1 : Fin 3).succ 0 (2 : Fin 3).succ-r (2 : Fin 3).succ 0 (1 : Fin 3).succ,
    r (2 : Fin 3).succ 0 (0 : Fin 3).succ-r (0 : Fin 3).succ 0 (2 : Fin 3).succ,
    r (0 : Fin 3).succ 0 (1 : Fin 3).succ-r (1 : Fin 3).succ 0 (0 : Fin 3).succ]

private def defectRows {H : Type*} [AddCommGroup H] (r : Fin 4 → Fin 4 → Fin 4 → H)
    (i : Fin 3) : H := r 0 0 i.succ - curlRows r i


private theorem sample_contracted_ae {Q : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {η : Measure Q}
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hJ : ∀ i k l, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r i k l t b = J (t,b) i k l)
    (i : Fin 4) :
    ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r i t b = contractRows (J (t,b)) i := by
  have hs : ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      (∑ k : Fin 4, r k k i) t b = ∑ k : Fin 4, J (t,b) k k i :=
    nested_sum (m := m) (μ := η) Finset.univ
      (v := fun k : Fin 4 => r k k i) (f := fun k z => J z k k i) (fun k => hJ k k i)
  change ∀ᵐ t ∂m, ∀ᵐ b ∂η,
    (-(∑ k : Fin 4, r k k i)) t b = -(∑ k : Fin 4, J (t,b) k k i)
  exact nested_neg (m := m) (μ := η) (a := ∑ k : Fin 4, r k k i)
    (f := fun z => ∑ k : Fin 4, J z k k i) hs

private theorem sample_rotated_ae {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    {m : Measure ℝ} {η : Measure Q} {μ : Measure P} {j : ℝ × Q → P}
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (stock : (ℝ × Q) → EuclideanSpace ℝ (Fin 4))
    (rot : (ℝ × Q) → Fin 4 → Fin 4 → ℝ)
    (hC : ∀ i : Fin 4, ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r i t b = contractRows (J (t,b)) i)
    (hStock : ∀ᵐ t ∂m, ∀ᵐ b ∂η, d (j (t,b)) = stock (t,b))
    (hPhys : ∀ z i, contractRows (J z) i = ∑ a : Fin 4, rot z i a * stock z a) :
    ∀ᵐ t ∂m, ∀ᵐ b ∂η, ∀ i : Fin 4,
      contractRows r i t b = ∑ a : Fin 4, rot (t,b) i a * d (j (t,b)) a := by
  have hTime : ∀ᵐ t ∂m, ∀ i : Fin 4, ∀ᵐ b ∂η,
      contractRows r i t b = contractRows (J (t,b)) i := ae_all_iff.mpr hC
  filter_upwards [hTime,hStock] with t ht hd
  have hSpace : ∀ᵐ b ∂η, ∀ i : Fin 4,
      contractRows r i t b = contractRows (J (t,b)) i := ae_all_iff.mpr ht
  filter_upwards [hSpace,hd] with b hb hbd i
  rw [hb i,hbd]
  exact hPhys (t,b) i

private theorem sample_single_row_majorant {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    {m : Measure ℝ} {η : Measure Q} [SFinite η] {μ : Measure P} {U : Set P}
    {j : ℝ × Q → P} (hj : MeasurePreserving j (m.prod η) (μ.restrict U))
    (r : Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (p : Fin 4 → Lp ℝ 2 (m.prod η))
    (f : Fin 4 → ℝ × Q → ℝ)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (stock : (ℝ × Q) → EuclideanSpace ℝ (Fin 4))
    (hL : ∀ k, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r k t b = p k (t,b))
    (hJ : ∀ k, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r k t b = f k (t,b))
    (hStock : ∀ᵐ t ∂m, ∀ᵐ b ∂η, d (j (t,b)) = stock (t,b))
    (hPhys : ∀ z, ‖-(∑ k : Fin 4, f k z)‖ ≤ ‖stock z‖) :
    ‖-(∑ k : Fin 4, r k)‖ₑ ≤ ‖d‖ₑ := by
  let w : Lp ℝ 2 (m.prod η) := -(∑ k : Fin 4, p k)
  let s : Lp (Lp ℝ 2 η) 2 m := -(∑ k : Fin 4, r k)
  have hp : ∀ᵐ z ∂m.prod η, w z = -(∑ k : Fin 4, p k z) := by
    filter_upwards [Lp.coeFn_neg (∑ k : Fin 4, p k),finite_lp_coe Finset.univ p] with z hz hs
    change w z = -((∑ k : Fin 4, p k) z) at hz
    rw [hz,hs]
  have hP : ∀ᵐ t ∂m, ∀ᵐ b ∂η, w (t,b) = -(∑ k : Fin 4, p k (t,b)) :=
    Measure.ae_ae_of_ae_prod hp
  have hLsum : ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      (∑ k : Fin 4, r k) t b = ∑ k : Fin 4, p k (t,b) :=
    nested_sum (m := m) (μ := η) Finset.univ (v := r) (f := fun k z => p k z) hL
  have hS : ∀ᵐ t ∂m, ∀ᵐ b ∂η, s t b = -(∑ k : Fin 4, p k (t,b)) :=
    nested_neg (m := m) (μ := η) (a := ∑ k : Fin 4, r k)
      (f := fun z => ∑ k : Fin 4, p k z) hLsum
  have hJsum : ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      (∑ k : Fin 4, r k) t b = ∑ k : Fin 4, f k (t,b) :=
    nested_sum (m := m) (μ := η) Finset.univ (v := r) (f := f) hJ
  have hJS : ∀ᵐ t ∂m, ∀ᵐ b ∂η, s t b = -(∑ k : Fin 4, f k (t,b)) :=
    nested_neg (m := m) (μ := η) (a := ∑ k : Fin 4, r k)
      (f := fun z => ∑ k : Fin 4, f k z) hJsum
  have hRead : ∀ᵐ t ∂m, ∀ᵐ b ∂η, s t b = w (t,b) := by
    filter_upwards [hP,hS] with t ht ht'
    filter_upwards [ht,ht'] with b hb hb'
    exact hb'.trans hb.symm
  have hMaj : ∀ᵐ t ∂m, ∀ᵐ b ∂η, ‖w (t,b)‖ ≤ ‖d (j (t,b))‖ := by
    filter_upwards [hRead,hJS,hStock] with t ht ht' hd
    filter_upwards [ht,ht',hd] with b hb hb' hbd
    rw [← hb,hb',hbd]
    exact hPhys (t,b)
  exact sliced_end_majorant hj w s d hRead hMaj

private theorem sample_temporal_law {Q : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {η : Measure Q}
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hC : ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r 0 t b = contractRows (J (t,b)) 0)
    (hY : ∀ k : Fin 3, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r k.succ 0 k.succ t b = J (t,b) k.succ 0 k.succ)
    (hPhys : ∀ z, contractRows (J z) 0 = -divRows (J z)) :
    contractRows r 0 = -divRows r := by
  have hs : ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      (∑ k : Fin 3, r k.succ 0 k.succ) t b = ∑ k : Fin 3, J (t,b) k.succ 0 k.succ :=
    nested_sum (m := m) (μ := η) Finset.univ
      (v := fun k : Fin 3 => r k.succ 0 k.succ)
      (f := fun k z => J z k.succ 0 k.succ) hY
  have hDiv : ∀ᵐ t ∂m, ∀ᵐ b ∂η, divRows r t b = divRows (J (t,b)) := by
    change ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      (-(∑ k : Fin 3, r k.succ 0 k.succ)) t b = -(∑ k : Fin 3, J (t,b) k.succ 0 k.succ)
    exact nested_neg (m := m) (μ := η) (a := ∑ k : Fin 3, r k.succ 0 k.succ)
      (f := fun z => ∑ k : Fin 3, J z k.succ 0 k.succ) hs
  have hND : ∀ᵐ t ∂m, ∀ᵐ b ∂η, (-divRows r) t b = -divRows (J (t,b)) :=
    nested_neg (m := m) (μ := η) (a := divRows r) (f := fun z => divRows (J z)) hDiv
  have hEq : ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r 0 t b = (-divRows r) t b := by
    filter_upwards [hC,hND] with t ht ht'
    filter_upwards [ht,ht'] with b hb hb'
    exact hb.trans ((hPhys (t,b)).trans hb'.symm)
  exact nested_ext (m := m) (μ := η) (a := contractRows r 0) (b := -divRows r) hEq

private theorem sample_curl_ae {Q : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {η : Measure Q}
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hY : ∀ k l : Fin 3, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r k.succ 0 l.succ t b = J (t,b) k.succ 0 l.succ)
    (i : Fin 3) : ∀ᵐ t ∂m, ∀ᵐ b ∂η, curlRows r i t b = curlRows (J (t,b)) i := by
  fin_cases i
  · exact nested_sub (m := m) (μ := η)
      (a := r (1 : Fin 3).succ 0 (2 : Fin 3).succ)
      (b := r (2 : Fin 3).succ 0 (1 : Fin 3).succ)
      (f := fun z => J z (1 : Fin 3).succ 0 (2 : Fin 3).succ)
      (g := fun z => J z (2 : Fin 3).succ 0 (1 : Fin 3).succ)
      (hY 1 2) (hY 2 1)
  · exact nested_sub (m := m) (μ := η)
      (a := r (2 : Fin 3).succ 0 (0 : Fin 3).succ)
      (b := r (0 : Fin 3).succ 0 (2 : Fin 3).succ)
      (f := fun z => J z (2 : Fin 3).succ 0 (0 : Fin 3).succ)
      (g := fun z => J z (0 : Fin 3).succ 0 (2 : Fin 3).succ)
      (hY 2 0) (hY 0 2)
  · exact nested_sub (m := m) (μ := η)
      (a := r (0 : Fin 3).succ 0 (1 : Fin 3).succ)
      (b := r (1 : Fin 3).succ 0 (0 : Fin 3).succ)
      (f := fun z => J z (0 : Fin 3).succ 0 (1 : Fin 3).succ)
      (g := fun z => J z (1 : Fin 3).succ 0 (0 : Fin 3).succ)
      (hY 0 1) (hY 1 0)

private theorem sample_spatial_law {Q : Type*} [MeasurableSpace Q]
    {m : Measure ℝ} {η : Measure Q}
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i : Fin 3)
    (hC : ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r i.succ t b = contractRows (J (t,b)) i.succ)
    (hT : ∀ᵐ t ∂m, ∀ᵐ b ∂η, r 0 0 i.succ t b = J (t,b) 0 0 i.succ)
    (hR : ∀ᵐ t ∂m, ∀ᵐ b ∂η, curlRows r i t b = curlRows (J (t,b)) i)
    (hPhys : ∀ z, contractRows (J z) i.succ = -defectRows (J z) i) :
    contractRows r i.succ = -defectRows r i := by
  have hD : ∀ᵐ t ∂m, ∀ᵐ b ∂η, defectRows r i t b = defectRows (J (t,b)) i := by
    change ∀ᵐ t ∂m, ∀ᵐ b ∂η, (r 0 0 i.succ - curlRows r i) t b =
      J (t,b) 0 0 i.succ - curlRows (J (t,b)) i
    exact nested_sub (m := m) (μ := η) (a := r 0 0 i.succ) (b := curlRows r i)
      (f := fun z => J z 0 0 i.succ) (g := fun z => curlRows (J z) i) hT hR
  have hd : ∀ᵐ t ∂m, ∀ᵐ b ∂η, (-defectRows r i) t b = -defectRows (J (t,b)) i :=
    nested_neg (m := m) (μ := η) (a := defectRows r i) (f := fun z => defectRows (J z) i) hD
  have hEq : ∀ᵐ t ∂m, ∀ᵐ b ∂η, contractRows r i.succ t b = (-defectRows r i) t b := by
    filter_upwards [hC,hd] with t ht ht'
    filter_upwards [ht,ht'] with b hb hb'
    exact hb.trans ((hPhys (t,b)).trans hb'.symm)
  exact nested_ext (m := m) (μ := η) (a := contractRows r i.succ) (b := -defectRows r i) hEq

private theorem sample_signed_slice_laws {Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    {m : Measure ℝ} {η : Measure Q} [SFinite η] {μ : Measure P} {U : Set P}
    {j : ℝ × Q → P} (hj : MeasurePreserving j (m.prod η) (μ.restrict U))
    (r : Fin 4 → Fin 4 → Fin 4 → Lp (Lp ℝ 2 η) 2 m)
    (p : Fin 4 → Fin 4 → Fin 4 → Lp ℝ 2 (m.prod η))
    (J : (ℝ × Q) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (stock : (ℝ × Q) → EuclideanSpace ℝ (Fin 4))
    (rot : (ℝ × Q) → Fin 4 → Fin 4 → ℝ)
    (hL : ∀ i k l, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r i k l t b = p i k l (t,b))
    (hJ : ∀ i k l, ∀ᵐ t ∂m, ∀ᵐ b ∂η, r i k l t b = J (t,b) i k l)
    (hStock : ∀ᵐ t ∂m, ∀ᵐ b ∂η, d (j (t,b)) = stock (t,b))
    (hPhys : ∀ z,
      (∀ i, contractRows (J z) i = ∑ a : Fin 4, rot z i a * stock z a) ∧
      (∀ i, ‖contractRows (J z) i‖ ≤ ‖stock z‖) ∧
      contractRows (J z) 0 = -divRows (J z) ∧
      ∀ i, contractRows (J z) i.succ = -defectRows (J z) i) :
    (∀ᵐ t ∂m, ∀ᵐ b ∂η, ∀ i : Fin 4,
      contractRows r i t b = ∑ a : Fin 4, rot (t,b) i a * d (j (t,b)) a) ∧
    (∀ i, ‖contractRows r i‖ₑ ≤ ‖d‖ₑ) ∧
    contractRows r 0 = -divRows r ∧
    ∀ i, contractRows r i.succ = -defectRows r i := by
  have hC (i : Fin 4) : ∀ᵐ t ∂m, ∀ᵐ b ∂η,
      contractRows r i t b = contractRows (J (t,b)) i :=
    sample_contracted_ae r J hJ i
  refine ⟨?_,?_,?_,?_⟩
  · exact sample_rotated_ae r J d stock rot hC hStock (fun z => (hPhys z).1)
  · intro i
    change ‖-(∑ k : Fin 4, r k k i)‖ₑ ≤ ‖d‖ₑ
    exact sample_single_row_majorant hj (fun k => r k k i) (fun k => p k k i)
      (fun k z => J z k k i) d stock (fun k => hL k k i) (fun k => hJ k k i)
      hStock (fun z => (hPhys z).2.1 i)
  · exact sample_temporal_law r J (hC 0) (fun k => hJ k.succ 0 k.succ)
      (fun z => (hPhys z).2.2.1)
  · intro i
    have hR : ∀ᵐ t ∂m, ∀ᵐ b ∂η, curlRows r i t b = curlRows (J (t,b)) i :=
      sample_curl_ae r J (fun k l => hJ k.succ 0 l.succ) i
    exact sample_spatial_law r J i (hC i.succ) (hJ 0 0 i.succ) hR (fun z => (hPhys z).2.2.2 i)

private theorem limiting_signed_slice_laws {H V : Type*} [NormedAddCommGroup H] [NormedAddCommGroup V]
    (r : ℕ → Fin 4 → Fin 4 → Fin 4 → H) (rLim : Fin 4 → Fin 4 → Fin 4 → H)
    (d : ℕ → V) (dLim : V)
    (hR : ∀ i k l, Tendsto (fun n => r n i k l) atTop (𝓝 (rLim i k l)))
    (hD : Tendsto d atTop (𝓝 dLim))
    (hSample : ∀ n, (∀ i, ‖contractRows (r n) i‖ₑ ≤ ‖d n‖ₑ) ∧
      contractRows (r n) 0 = -divRows (r n) ∧
      ∀ i, contractRows (r n) i.succ = -defectRows (r n) i) :
    (∀ i, ‖contractRows rLim i‖ₑ ≤ ‖dLim‖ₑ) ∧
    contractRows rLim 0 = -divRows rLim ∧
    ∀ i, contractRows rLim i.succ = -defectRows rLim i := by
  have hTD (i : Fin 4) : Tendsto (fun n => contractRows (r n) i) atTop (𝓝 (contractRows rLim i)) := by
    change Tendsto (fun n => -(∑ k : Fin 4, r n k k i)) atTop
      (𝓝 (-(∑ k : Fin 4, rLim k k i)))
    exact (tendsto_finsetSum Finset.univ (fun k _ => hR k k i)).neg
  have hTDiv : Tendsto (fun n => divRows (r n)) atTop (𝓝 (divRows rLim)) := by
    change Tendsto (fun n => -(∑ k : Fin 3, r n k.succ 0 k.succ)) atTop
      (𝓝 (-(∑ k : Fin 3, rLim k.succ 0 k.succ)))
    exact (tendsto_finsetSum Finset.univ (fun k : Fin 3 => fun _ => hR k.succ 0 k.succ)).neg
  have hTCurl (i : Fin 3) : Tendsto (fun n => curlRows (r n) i) atTop (𝓝 (curlRows rLim i)) := by
    fin_cases i
    · exact (hR (1 : Fin 3).succ 0 (2 : Fin 3).succ).sub (hR (2 : Fin 3).succ 0 (1 : Fin 3).succ)
    · exact (hR (2 : Fin 3).succ 0 (0 : Fin 3).succ).sub (hR (0 : Fin 3).succ 0 (2 : Fin 3).succ)
    · exact (hR (0 : Fin 3).succ 0 (1 : Fin 3).succ).sub (hR (1 : Fin 3).succ 0 (0 : Fin 3).succ)
  have hTF (i : Fin 3) : Tendsto (fun n => defectRows (r n) i) atTop (𝓝 (defectRows rLim i)) := by
    change Tendsto (fun n => r n 0 0 i.succ - curlRows (r n) i) atTop
      (𝓝 (rLim 0 0 i.succ - curlRows rLim i))
    exact (hR 0 0 i.succ).sub (hTCurl i)
  refine ⟨?_,?_,?_⟩
  · intro i
    exact le_of_tendsto_of_tendsto
      ((continuous_enorm.tendsto (contractRows rLim i)).comp (hTD i))
      ((continuous_enorm.tendsto dLim).comp hD) (Eventually.of_forall fun n => (hSample n).1 i)
  · have he : (fun n => contractRows (r n) 0) = (fun n => -divRows (r n)) :=
      funext fun n => (hSample n).2.1
    apply tendsto_nhds_unique (hTD 0)
    rw [he]
    exact hTDiv.neg
  · intro i
    have he : (fun n => contractRows (r n) i.succ) = (fun n => -defectRows (r n) i) :=
      funext fun n => (hSample n).2.2 i
    apply tendsto_nhds_unique (hTD i.succ)
    rw [he]
    exact (hTF i).neg


/-- The entire same-end analytical packet is elaborated independently of the
large axis-chart existential telescope. Every input is the actual parent
reading, physical row witness, or strong limit, not an extra public premise. -/
private theorem actual_one_end_analytic_packet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let H₃ := Lp V₃ 2 μ
    let H₁ := Lp V₁ 2 μ
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : V₃)
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    ∀ (side : Bool)
      (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
      (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (P₁ : Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
      (L₁ : Fin 4 → Fin 4 → Fin 4 → H₃ → Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol),
      let z := fun (r : ℝ × EndBase K side) => c (endTimeCylinder K side r)
      let endRead := fun r => (z r).val
      MeasurePreserving endRead (timeVol.prod (spaceVol side)) (μ.restrict (nativeEndRegion G side)) →
      (∀ w : NativeEndCylinder K side,
        let p : UnitS3 × Completion.PositiveTime :=
          (w.1.val,⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
        ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          ASDGeometry.endPoint G side p hp = (c w).val ∧
          ∀ i : Fin 4,
            let Kb := ASDGeometry.endKnot (K := K) side
            let b := ASDGeometry.endBoundaryPoint G side p hp
            let spatial := fun l : Fin 3 =>
              mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
                (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l)
            let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
              Fin.cons (0,ASDGeometry.endTimeSign side) (fun l => (spatial l,0))
            HEq (frame (c w) i) (ASDGeometry.endVector G side p hp (v i))) →
      (∀ (i k l : Fin 4) (v : H₃), ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side),
        L₁ i k l v t b = P₁ i k l v (t,b)) →
      ∀ (v : ℕ → H₃) (vLim : H₃) (d : ℕ → H₁) (dLim : H₁) (β : ℕ → F),
        (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n))) →
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        (∀ n, v n =ᵐ[μ] readOne (β n)) →
        (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, d n q i = -(∑ j : Fin 4, v n q (j,j,i))) →
        (∀ (n : ℕ) (i k l : Fin 4), ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side),
          L₁ i k l (v n) t b =
            CovariantSobolev.jetAt ℝ g Dref (tensor (β n)) 1 (endRead (t,b))
              ![frame (z (t,b)) i,frame (z (t,b)) k,frame (z (t,b)) l]) →
        (∀ (i k l : Fin 4), Tendsto (fun n => L₁ i k l (v n)) atTop
          (𝓝 (L₁ i k l vLim))) →
        Tendsto d atTop (𝓝 dLim) →
        let rows := fun (a : H₃) (i k l : Fin 4) => L₁ i k l a
        let rot := fun (r : ℝ × EndBase K side) (i a : Fin 4) =>
          g.tensor (endRead r) (frame (z r) i) (e (endRead r) a)
        (∀ n, ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side), ∀ i : Fin 4,
          contractRows (rows (v n)) i t b = ∑ a : Fin 4, rot (t,b) i a * d n (endRead (t,b)) a) ∧
        (∀ i, ‖contractRows (rows vLim) i‖ₑ ≤ ‖dLim‖ₑ) ∧
        contractRows (rows vLim) 0 = -divRows (rows vLim) ∧
        ∀ i, contractRows (rows vLim) i.succ = -defectRows (rows vLim) i := by
  intro G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₃ V₁ H₃ H₁ F e Dref tensor readOne timeVol spaceVol side c frame P₁ L₁ z endRead hMP hFrame hL v vLim d dLim β hSmooth hSelf hRaw hδ hJ hR hD rows rot
  let _ : SFinite (spaceVol side) := by dsimp only [spaceVol,endBaseVolume]; infer_instance
  let phys := fun (n : ℕ) (r : ℝ × EndBase K side) (i j k : Fin 4) =>
    CovariantSobolev.jetAt ℝ g Dref (tensor (β n)) 1 (endRead r)
      ![frame (z r) i,frame (z r) j,frame (z r) k]
  let stock := fun (n : ℕ) (r : ℝ × EndBase K side) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne (β n) (endRead r) (j,j,i))) : V₁)
  have hPoint (n : ℕ) (r : ℝ × EndBase K side) :
      (∀ i, contractRows (phys n r) i = ∑ a : Fin 4, rot r i a * stock n r a) ∧
      (∀ i, ‖contractRows (phys n r) i‖ ≤ ‖stock n r‖) ∧
      contractRows (phys n r) 0 = -divRows (phys n r) ∧
      ∀ i, contractRows (phys n r) i.succ = -defectRows (phys n r) i := by
    let w := endTimeCylinder K side r
    let p : UnitS3 × Completion.PositiveTime :=
      (w.1.val,⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    obtain ⟨hp,hq,hcols⟩ := hFrame w
    exact transported_actual_physical_rows S hG (β n) (hSmooth n) (hSelf n)
      side p w.2.property hp (endRead r) hq (frame (z r)) hcols
  have hStock (n : ℕ) : ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side), d n (endRead (t,b)) = stock n (t,b) :=
    stock_sample_pull hMP (v n) (d n) (readOne (β n)) (hRaw n) (hδ n)
  have hSample (n : ℕ) :
      (∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side), ∀ i : Fin 4,
        contractRows (rows (v n)) i t b = ∑ a : Fin 4, rot (t,b) i a * d n (endRead (t,b)) a) ∧
      (∀ i, ‖contractRows (rows (v n)) i‖ₑ ≤ ‖d n‖ₑ) ∧
      contractRows (rows (v n)) 0 = -divRows (rows (v n)) ∧
      ∀ i, contractRows (rows (v n)) i.succ = -defectRows (rows (v n)) i :=
    sample_signed_slice_laws hMP (rows (v n)) (fun i k l => P₁ i k l (v n))
      (phys n) (d n) (stock n) rot (fun i k l => hL i k l (v n))
      (hJ n) (hStock n) (hPoint n)
  exact ⟨fun n => (hSample n).1,
    limiting_signed_slice_laws (fun n => rows (v n)) (rows vLim) d dLim hR hD (fun n => (hSample n).2)⟩

private theorem zero_end_packet_from_same_codifferential {H V : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup V]
    (r : Fin 4 → Fin 4 → Fin 4 → H) (d : V) (hd : d = 0)
    (hNorm : ∀ i, ‖contractRows r i‖ₑ ≤ ‖d‖ₑ)
    (hLaws : contractRows r 0 = -divRows r ∧
      ∀ i, contractRows r i.succ = -defectRows r i) :
    divRows r = 0 ∧ ∀ i, defectRows r i = 0 := by
  have hdNorm : ‖d‖ₑ = 0 := (congrArg (fun w : V => ‖w‖ₑ) hd).trans enorm_zero
  have hz (i : Fin 4) : contractRows r i = 0 :=
    enorm_eq_zero.mp (le_antisymm ((hNorm i).trans_eq hdNorm) bot_le)
  exact ⟨neg_eq_zero.mp (hLaws.1.symm.trans (hz 0)),
    fun i => neg_eq_zero.mp ((hLaws.2 i).symm.trans (hz i.succ))⟩

/-- The same original scalar graph witnesses and measured end slices retain the
signed codifferential equations in the exact uncut kernel. Cut sections retain
their own codifferential majorant and need not vanish. -/
theorem the_same_selected_scalar_kernel_has_its_actual_end_codifferential_slices :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  let _expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let a₃ := (![1,0,0,0] : Fin 4 → Fin 4);
  let b₃ := (![2,3,1,2] : Fin 4 → Fin 4);
  let c₃ := (![3,2,3,1] : Fin 4 → Fin 4);
  let _W := fun (v : V₃) (i : Fin 4) =>
    v (a₃ i,b₃ i,c₃ i) + v (b₃ i,c₃ i,a₃ i) + v (c₃ i,a₃ i,b₃ i);
  let signedCycle := fun (a : Fin 6 → Fin 4 → ℝ) (r : Fin 4) =>
    (![a 3 1 + a 4 2 + a 5 3, -a 3 0 - a 1 3 + a 2 2,
      -a 4 0 - a 2 1 + a 0 3, -a 5 0 - a 0 2 + a 1 1] : Fin 4 → ℝ) r;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions),
          let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ));
          let spaceVol := endBaseVolume K ν;
          let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol;
          ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
            (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
              Fin 4 → TangentSpace (𝓡 4) q.val)
            (P₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (P₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (L₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Slice side)
            (L₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Slice side),
            let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
            let endRead := fun side x => (z side x).val;
            (∀ side, ActualUncutEndRead S side (c side)) ∧
            (∀ side, MeasurePreserving (endRead side) (timeVol.prod (spaceVol side))
              (μ.restrict (nativeEndRegion G side))) ∧
            (∀ side (w : NativeEndCylinder K side),
              let p : UnitS3 × Completion.PositiveTime :=
                (w.1.val,⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩);
              ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                ASDGeometry.endPoint G side p hp = (c side w).val ∧
                ∀ i : Fin 4,
                  let Kb := ASDGeometry.endKnot (K := K) side;
                  let b := ASDGeometry.endBoundaryPoint G side p hp;
                  let spatial := fun l : Fin 3 =>
                    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
                      (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l);
                  let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
                    Fin.cons (0,ASDGeometry.endTimeSign side) (fun l => (spatial l,0));
                  HEq (frame side (c side w) i) (ASDGeometry.endVector G side p hp (v i))) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let D := ASDAdjoint.OffAxisSource (G := G) ν C;
              let φ := ASDAdjoint.coverPoint ν C;
              let j := ASDAdjoint.coverTangent ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
                (S.metricData.normalConnections s);
              let μc := chartMeasure U ρ;
              let V := (volume : Measure (Model 4));
              let b := EuclideanSpace.basisFun (Fin 4) ℝ;
              ∀ (T : ℝ) (N₀ : Set M), IsOpen N₀ → Completion.surfaceMap disk s ∈ N₀ →
                N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set M, IsOpen W₀ ∧ Completion.surfaceMap disk s ∈ W₀ ∧
                    W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set M) (χ : M → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∃ (R : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
                        (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
                        (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
                        (∀ (x : X) (i : Fin 6), (fun z => R i x z) =ᵐ[μc] fun z => E0 i x z) ∧
                        (∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                          ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                          Integrable (fun z => ψ z * E1 i k x z) V ∧
                          Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
                          (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V)) ∧
                        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
                          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
                        let gram := CovariantSobolev.metricGram gc;
                        ∃ σ : Model 4 → ℝ,
                          ContDiffOn ℝ ∞ σ U ∧
                          (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
                          (∀ z : D, σ z.val =
                            if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
                              then (1 : ℝ) else -1) ∧
                          (∀ z : Model 4, (gram z).PosDef) ∧
                          ∀ x : X, δ x = 0 →
                            (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                            ∃ (β γ : ℕ → Core) (y : ℕ → X)
                              (f : ℕ → Fin 6 → Model 4 → ℝ),
                              (∀ n, (y n).val = graph (β n) ∧
                                (Cut (y n)).val = graph (γ n) ∧
                                ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                              Tendsto y atTop (𝓝 x) ∧
                              Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                              Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                              (∀ (n : ℕ) (i : Fin 6), ContDiff ℝ ∞ (f n i) ∧
                                tsupport (f n i) ⊆ L ∧
                                ((fun z => R i (y n) z) =ᵐ[μc] f n i) ∧
                                ((fun z => E0 i (y n) z) =ᵐ[V] f n i) ∧
                                (∀ k : Fin 4, (fun z => E1 i k (y n) z) =ᵐ[V]
                                  fun z => fderiv ℝ (f n i) z (b k))) ∧
                              (∀ (n : ℕ),
                                ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                                  ContDiffOn ℝ ∞ lift U ∧
                                  (∀ z : D, ∀ v : Fin 2 → Model 4,
                                    lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧

                                    (∀ i : Fin 6, EqOn (f n i)
                                      (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) ∧
                                    ∀ z ∈ U, ∀ r : Fin 4,
                                      extDeriv lift z ![b (a₃ r), b (b₃ r), b (c₃ r)] =
                                        signedCycle (fun i k => fderiv ℝ (f n i) z (b k)) r) ∧
                              let W := U ∩ coverMap ⁻¹' O;
                              V (W ∩ {z | ASDGeometry.normalProjection z = 0}) = 0 ∧
                              (∀ᵐ z ∂V, z ∈ W → ∀ r : Fin 4,
                                signedCycle (fun i k => E1 i k x z) r = 0) ∧
                              (∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                                (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0) ∧
                              let a := fun (i : Fin 6) z => E0 i x z;
                              let aStar := fun (i : Fin 6) z => actualCoverStar σ gram a i z;
                              (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
                                f n i z = actualCoverStar σ gram (f n) i z) ∧
                              (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
                              (∀ᵐ z ∂V, ∀ i : Fin 6, a i z = aStar i z) ∧
                              (∀ (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                                ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                                Integrable (fun z => fderiv ℝ ψ z (b k) * aStar i z) V ∧
                                (∫ z, ψ z * E1 i k x z ∂V) =
                                  -(∫ z, fderiv ℝ ψ z (b k) * aStar i z ∂V)) ∧
                              (∀ (r : Fin 4) (ψ : Model 4 → ℝ),
                                ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
                                Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r) V ∧
                                (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r ∂V) = 0 ∧
                                Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r) V ∧
                                (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r ∂V) = 0) ∧
                              let ys := fun (cut : Bool) n => if cut then Cut (y n) else y n;
                              let xs := fun (cut : Bool) => if cut then Cut x else x;
                              let βs := fun (cut : Bool) n => if cut then γ n else β n;
                              (∀ (cut side : Bool) (i k : Fin 4),
                                Tendsto (fun n => L₀ side i k (Z (ys cut n))) atTop
                                  (𝓝 (L₀ side i k (Z (xs cut))))) ∧
                              (∀ (cut side : Bool) (i k l : Fin 4),
                                Tendsto (fun n => L₁ side i k l (A (ys cut n))) atTop
                                  (𝓝 (L₁ side i k l (A (xs cut))))) ∧
                              (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k : Fin 4),
                                ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                                  L₀ side i k (Z (ys cut n)) t yb =
                                    (βs cut n).val (endRead side (t,yb))
                                      ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k]) ∧
                              (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                                ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                                  L₁ side i k l (A (ys cut n)) t yb =
                                    CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                      (endRead side (t,yb))
                                        ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                          frame side (z side (t,yb)) l]) ∧
                              let Cδ := fun (side : Bool) (v : X) (i : Fin 4) =>
                                -(∑ j : Fin 4, L₁ side j j i (A v));
                              let Y := fun (side : Bool) (v : X) (j i : Fin 3) =>
                                L₁ side j.succ 0 i.succ (A v);
                              let curl := fun (side : Bool) (v : X) =>
                                (![Y side v 1 2 - Y side v 2 1, Y side v 2 0 - Y side v 0 2,
                                  Y side v 0 1 - Y side v 1 0] : Fin 3 → Slice side);
                              let div := fun (side : Bool) (v : X) => -(∑ i : Fin 3, Y side v i i);
                              let defect := fun (side : Bool) (v : X) (i : Fin 3) =>
                                L₁ side 0 0 i.succ (A v) - curl side v i;
                              (∀ (cut side : Bool) (n : ℕ), ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side),
                                ∀ i : Fin 4, Cδ side (ys cut n) i t b =
                                  ∑ a : Fin 4,
                                    g.tensor (endRead side (t,b)) (frame side (z side (t,b)) i)
                                      (e (endRead side (t,b)) a) * δ (ys cut n) (endRead side (t,b)) a) ∧
                              (∀ (cut side : Bool) (i : Fin 4),
                                ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
                              (∀ (cut side : Bool),
                                Cδ side (xs cut) 0 = -div side (xs cut) ∧
                                ∀ i : Fin 3, Cδ side (xs cut) i.succ = -defect side (xs cut) i) ∧
                              ∀ side : Bool, div side x = 0 ∧ ∀ i : Fin 3, defect side x i = 0 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A Z
    _expand _a₃ _b₃ _c₃ _W signedCycle hFrames
  obtain ⟨star,Jnative,δ,d,hGlobal⟩ :=
    OriginalSelectedScalarKernelHasItsActualSignedEndSlices.the_same_selected_scalar_kernel_has_its_actual_signed_end_slices
      S hFrames
  refine ⟨star,Jnative,δ,d,?_⟩
  obtain ⟨hJnative,hδ,hKernel,endData⟩ := hGlobal
  refine ⟨hJnative,hδ,hKernel,?_⟩
  intro hG timeVol spaceVol Slice
  obtain ⟨c,frame,P₀,P₁,L₀,L₁,hEnds⟩ := endData hG
  let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
  let endRead := fun side x => (z side x).val
  refine ⟨c,frame,P₀,P₁,L₀,L₁,?_⟩
  obtain ⟨hActual,hMP,hFrame,hL₀,hL₁,makeLocal⟩ := hEnds
  refine ⟨hActual,hMP,hFrame,hL₀,hL₁,?_⟩
  intro s C U D φ jat coverMap ρ μc V b T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀,hW₀,hsW₀,hWSub,hCutData⟩ := makeLocal s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀,hW₀,hsW₀,hWSub,?_⟩
  obtain ⟨O,Q,χ,Cut,hCutRows⟩ := hCutData
  refine ⟨O,Q,χ,Cut,?_⟩
  obtain ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,hChartReads⟩ := hCutRows
  refine ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,?_⟩
  obtain ⟨Rc,E0,E1,hJoint,hWeak,hOrientation⟩ := hChartReads
  refine ⟨Rc,E0,E1,hJoint,hWeak,?_⟩
  obtain ⟨σ,hσ,hSign,hOrient,hGram,hxData⟩ := hOrientation
  refine ⟨σ,hσ,hSign,hOrient,hGram,?_⟩
  intro x hx
  obtain ⟨hPhys,hSequences⟩ := hxData x hx
  refine ⟨hPhys,?_⟩
  obtain ⟨β,γ,y,f,hApprox⟩ := hSequences
  refine ⟨β,γ,y,f,?_⟩
  obtain ⟨hSeq,hy,hdy,hdc,hf,hLift,hAxisRows⟩ := hApprox
  refine ⟨hSeq,hy,hdy,hdc,hf,hLift,?_⟩
  obtain ⟨hNull,hCyclic,hClosed,hHodgeRows⟩ := hAxisRows
  refine ⟨hNull,hCyclic,hClosed,?_⟩
  obtain ⟨hFn,hSupport,hFixed,hWeakHodge,hWeakExterior,hEndRows⟩ := hHodgeRows
  refine ⟨hFn,hSupport,hFixed,hWeakHodge,hWeakExterior,?_⟩
  intro ys xs βs
  obtain ⟨hZlimit,hAlimit,hBread,hJread⟩ := hEndRows
  refine ⟨hZlimit,hAlimit,hBread,hJread,?_⟩
  intro Cδ Y curl div defect
  have hcX (cut : Bool) : Tendsto (ys cut) atTop (𝓝 (xs cut)) := by
    cases cut
    · exact hy
    · exact (Cut.continuous.tendsto x).comp hy
  have hSame (cut : Bool) (n : ℕ) : (ys cut n).val = graph (βs cut n) := by
    cases cut
    · exact (hSeq n).1
    · exact (hSeq n).2.1
  have hRaw (cut : Bool) (n : ℕ) :
      A (ys cut n) =ᵐ[μ] readOne (βs cut n).val := by
    let w := βs cut n
    let hm := w.property.2.2.2.2.2
    have hA : A (ys cut n) = hm.toLp (readOne w.val) :=
      congrArg (fun v : WithLp 2 (H₂ × H₃) => (WithLp.ofLp v).2) (hSame cut n)
    rw [hA]
    exact hm.coeFn_toLp
  have hPacket (cut side : Bool) :
      (∀ n, ∀ᵐ t ∂timeVol, ∀ᵐ b ∂(spaceVol side), ∀ i : Fin 4,
        Cδ side (ys cut n) i t b =
          ∑ a : Fin 4, g.tensor (endRead side (t,b)) (frame side (z side (t,b)) i)
            (e (endRead side (t,b)) a) * δ (ys cut n) (endRead side (t,b)) a) ∧
      (∀ i, ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
      Cδ side (xs cut) 0 = -div side (xs cut) ∧
      ∀ i, Cδ side (xs cut) i.succ = -defect side (xs cut) i :=
    actual_one_end_analytic_packet S hG side (c side) (frame side) (P₁ side) (L₁ side)
      (hMP side) (hFrame side) (hL₁ side)
      (fun n => A (ys cut n)) (A (xs cut)) (fun n => δ (ys cut n)) (δ (xs cut))
      (fun n => (βs cut n).val) (fun n => (βs cut n).property.2.1)
      (fun n => (βs cut n).property.1) (hRaw cut) (fun n => hδ (ys cut n))
      (fun n => hJread cut n side) (hAlimit cut side)
      ((δ.continuous.tendsto (xs cut)).comp (hcX cut))
  refine ⟨fun cut side n => (hPacket cut side).1 n,
    fun cut side i => (hPacket cut side).2.1 i, fun cut side => (hPacket cut side).2.2,?_⟩
  intro side
  exact zero_end_packet_from_same_codifferential (fun i k l => L₁ side i k l (A x))
    (δ x) hx (hPacket false side).2.1 (hPacket false side).2.2

end KnotHolonomy.ProofExecution20261113.OriginalScalarKernelHasItsActualEndCodifferentialSlices
