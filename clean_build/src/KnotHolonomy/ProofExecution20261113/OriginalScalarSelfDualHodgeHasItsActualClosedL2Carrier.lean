import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualHodgeHasItsActualClosedL2Carrier

universe u

def ExpectedWholeB2284 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V := EuclideanSpace ℝ (Fin 6);
  let H := Lp V 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let pair := fun q (i : Fin 6) => ![
    CovariantSobolev.metricFrame g q (ASDGeometry.pairFirst i),
    CovariantSobolev.metricFrame g q (ASDGeometry.pairSecond i)];
  let read := fun (t : F) (q : P) => (WithLp.toLp 2 (fun i : Fin 6 => t q (pair q i)) : V);
  let hodge := fun (t : F) (q : P) => ASDGeometry.hodgeAt G g q (t q);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∃ star : H ≃ₗᵢ[ℝ] H,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ (t : F) (ht : MemLp (read t) 2 μ),
      ∃ hs : MemLp (read (hodge t)) 2 μ,
        star (ht.toLp (read t)) = hs.toLp (read (hodge t))) ∧
    let starCLM := star.toContinuousLinearEquiv.toContinuousLinearMap;
    let super := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ H + starCLM);
    let L := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (L : Set H) ∧
    (∀ x : H, super x ∈ L) ∧
    (∀ x : L, super x.val = x.val) ∧
    (∀ x y : H, inner ℝ (super x) y = inner ℝ x (super y)) ∧
    (∀ (t : F) (ht : MemLp (read t) 2 μ),
      let self := fun q => (1 / 2 : ℝ) • (t q + hodge t q);
      ∃ hp : MemLp (read self) 2 μ,
        super (ht.toLp (read t)) = hp.toLp (read self))


private abbrev Six := EuclideanSpace ℝ (Fin 6)

private theorem complementary_twice (i : Fin 6) :
    ASDGeometry.complementaryPair (ASDGeometry.complementaryPair i) = i := by
  fin_cases i <;> decide

private def complementaryPermutation : Equiv.Perm (Fin 6) where
  toFun := ASDGeometry.complementaryPair
  invFun := ASDGeometry.complementaryPair
  left_inv := complementary_twice
  right_inv := complementary_twice

private def permute : Six ≃ₗᵢ[ℝ] Six :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ complementaryPermutation

private theorem permute_apply (x : Six) (i : Fin 6) :
    permute x i = x (ASDGeometry.complementaryPair i) := rfl

private theorem permute_twice (x : Six) : permute (permute x) = x := by
  apply PiLp.ext
  intro i
  rw [permute_apply, permute_apply, complementary_twice]

private def signedRead {X : Type*} (sign : X → ℝ) (q : X) (v : Six) : Six :=
  sign q • permute v

private theorem signedRead_norm {X : Type*} (sign : X → ℝ)
    (hSign : ∀ q, sign q = 1 ∨ sign q = -1) (q : X) (v : Six) :
    ‖signedRead sign q v‖ = ‖v‖ := by
  rcases hSign q with h | h <;> simp [signedRead, h]

private theorem signedRead_twice {X : Type*} (sign : X → ℝ)
    (hSign : ∀ q, sign q = 1 ∨ sign q = -1) (q : X) (v : Six) :
    signedRead sign q (signedRead sign q v) = v := by
  rcases hSign q with h | h <;>
    simp [signedRead, h, permute_twice]

private theorem signedRead_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (sign : X → ℝ) (hMeas : AEStronglyMeasurable sign μ)
    (hSign : ∀ q, sign q = 1 ∨ sign q = -1)
    {f : X → Six} (hf : MemLp f 2 μ) :
    MemLp (fun q => signedRead sign q (f q)) 2 μ := by
  refine hf.congr_norm ?_ (ae_of_all μ fun q => (signedRead_norm sign hSign q (f q)).symm)
  exact hMeas.smul (permute.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)

private theorem exactSignedL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (sign : X → ℝ) (hMeas : AEStronglyMeasurable sign μ)
    (hSign : ∀ q, sign q = 1 ∨ sign q = -1) :
    ∃ star : Lp Six 2 μ ≃ₗᵢ[ℝ] Lp Six 2 μ,
      Function.Involutive star ∧
      ∀ x : Lp Six 2 μ, star x =ᵐ[μ] (fun q => signedRead sign q (x q)) := by
  let H := Lp Six 2 μ
  let lift : H → H := fun x =>
    (signedRead_memLp sign hMeas hSign (Lp.memLp x)).toLp (fun q => signedRead sign q (x q))
  have lift_ae (x : H) : lift x =ᵐ[μ] (fun q => signedRead sign q (x q)) :=
    (signedRead_memLp sign hMeas hSign (Lp.memLp x)).coeFn_toLp
  let map : H →ₗᵢ[ℝ] H :=
    { toFun := lift
      map_add' := fun x y => by
        apply Lp.ext
        filter_upwards [lift_ae (x + y), lift_ae x, lift_ae y, Lp.coeFn_add x y,
          Lp.coeFn_add (lift x) (lift y)] with q hxy hx hy hadd hsum
        change (lift (x + y)) q = (lift x + lift y) q
        rw [hxy, hsum]
        change signedRead sign q ((x + y) q) = lift x q + lift y q
        rw [hx, hy]
        have hpoint : (x + y) q = x q + y q := hadd
        rw [hpoint]
        simp only [signedRead, map_add, smul_add]
      map_smul' := fun c x => by
        apply Lp.ext
        filter_upwards [lift_ae (c • x), lift_ae x, Lp.coeFn_smul c x,
          Lp.coeFn_smul c (lift x)] with q hcx hx hsmul hsum
        change lift (c • x) q = (c • lift x) q
        rw [hcx, hsum]
        change signedRead sign q ((c • x) q) = c • lift x q
        rw [hx]
        have hpoint : (c • x) q = c • x q := hsmul
        rw [hpoint]
        simp only [signedRead, map_smul]
        exact smul_comm _ _ _
      norm_map' := fun x => by
        change ‖lift x‖ = ‖x‖
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        apply eLpNorm_congr_norm_ae (Lp.memLp (lift x)).aestronglyMeasurable (Lp.memLp x).aestronglyMeasurable
        filter_upwards [lift_ae x] with q hq
        rw [hq, signedRead_norm sign hSign] }
  have mapTwice : Function.Involutive map := by
    intro x
    apply Lp.ext
    filter_upwards [lift_ae (lift x), lift_ae x] with q hxx hx
    change lift (lift x) q = x q
    rw [hxx, hx]
    exact signedRead_twice sign hSign q (x q)
  let star := LinearIsometryEquiv.ofSurjective map mapTwice.surjective
  have hcoe : (star : H → H) = map := LinearIsometryEquiv.coe_ofSurjective _ _
  refine ⟨star, ?_, ?_⟩
  · intro x
    change (star : H → H) ((star : H → H) x) = x
    rw [hcoe]
    exact mapTwice x
  · intro x
    change (star : H → H) x =ᵐ[μ] _
    rw [hcoe]
    exact lift_ae x

private theorem closedProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (star : H ≃ₗᵢ[ℝ] H) (twice : Function.Involutive star) :
    let starCLM := star.toContinuousLinearEquiv.toContinuousLinearMap
    let super := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ H + starCLM)
    let L := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
    IsClosed (L : Set H) ∧
    (∀ x : H, super x ∈ L) ∧
    (∀ x : L, super x.val = x.val) ∧
    (∀ x y : H, inner ℝ (super x) y = inner ℝ x (super y)) := by
  intro starCLM super L
  have applySuper (x : H) : super x = (1 / 2 : ℝ) • (x + star x) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (starCLM - ContinuousLinearMap.id ℝ H).isClosed_ker
  · intro x
    change star (super x) - super x = 0
    rw [applySuper, map_smul, map_add, twice x, add_comm (star x), sub_self]
  · intro x
    have hx := x.property
    change star x.val - x.val = 0 at hx
    have hfix := sub_eq_zero.mp hx
    rw [applySuper, hfix, ← two_smul ℝ x.val, smul_smul]
    norm_num
  · intro x y
    have hInner : inner ℝ (star x) y = inner ℝ x (star y) := calc
      inner ℝ (star x) y = inner ℝ (star x) (star (star y)) := by rw [twice y]
      _ = inner ℝ x (star y) := star.inner_map_map x (star y)
    simp only [applySuper, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, hInner]

open private native_hodge_on_metricFrame wedgeCoeff unitVec preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private pair_unit_wedge from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation

theorem the_original_scalar_self_dual_hodge_has_its_actual_closed_l2_carrier :
    ExpectedWholeB2284.{u} := by
  intro K disk ν omega S G P g μ V H F ε pair read hodge hReads
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  obtain ⟨_, _, _, hMeas, hSign, _⟩ :=
    OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hReads
  obtain ⟨star, twice, starAE⟩ := exactSignedL2 μ ε hMeas hSign
  have hCoords (x : H) :
      ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i) := by
    filter_upwards [starAE x] with q hq
    intro i
    rw [show star x q = signedRead ε q (x q) from hq]
    change ε q * permute (x q) i = _
    rw [permute_apply]
  have readHodge (t : F) (q : P) : read (hodge t) q = signedRead ε q (read t q) := by
    apply PiLp.ext
    intro i
    change hodge t q (pair q i) = ε q • permute (read t q) i
    rw [permute_apply]
    change hodge t q (pair q i) = ε q • t q (pair q (ASDGeometry.complementaryPair i))
    have h := native_hodge_on_metricFrame G g q (t q) (ASDGeometry.pairFirst i)
      (ASDGeometry.pairSecond i)
    change hodge t q (pair q i) = ε q •
      (∑ k : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst i))
        (unitVec (ASDGeometry.pairSecond i)) k • t q (pair q (ASDGeometry.complementaryPair k))) at h
    simpa only [pair_unit_wedge, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  have hStarRead (f r : P → V) (hf : MemLp f 2 μ) (hr : MemLp r 2 μ)
      (h : ∀ q, signedRead ε q (f q) = r q) : star (hf.toLp f) = hr.toLp r := by
    apply Lp.ext
    filter_upwards [starAE (hf.toLp f), hf.coeFn_toLp, hr.coeFn_toLp] with q hq hfq hrq
    change star (hf.toLp f) q = hr.toLp r q
    rw [hq, hrq]
    change signedRead ε q (hf.toLp f q) = r q
    rw [hfq]
    exact h q
  have sameHodge (t : F) (ht : MemLp (read t) 2 μ) :
      ∃ hs : MemLp (read (hodge t)) 2 μ,
        star (ht.toLp (read t)) = hs.toLp (read (hodge t)) := by
    have hs : MemLp (read (hodge t)) 2 μ :=
      (memLp_congr_ae (ae_of_all μ fun q => (readHodge t q).symm)).mp
        (signedRead_memLp ε hMeas hSign ht)
    have hActualTwice : hodge (hodge t) = t := by
      funext q
      exact OriginalASDRegularSourcePRO002HigherNativeOrientation.original_native_hodge_twice
        S q ℝ (t q)
    have hBack : star (hs.toLp (read (hodge t))) = ht.toLp (read t) := by
      apply hStarRead _ _ hs ht
      intro q
      rw [← readHodge (hodge t) q, hActualTwice]
    exact ⟨hs, by rw [← hBack, twice]⟩
  refine ⟨star, twice, hCoords, sameHodge, ?_⟩
  obtain ⟨hClosed, hRange, hFix, hSelfAdj⟩ := closedProjection star twice
  dsimp only
  exact ⟨hClosed, hRange, hFix, hSelfAdj, fun t ht => by
    obtain ⟨hs, hRead⟩ := sameHodge t ht
    let self : F := fun q => (1 / 2 : ℝ) • (t q + hodge t q)
    have hPoint : read self = (1 / 2 : ℝ) • (read t + read (hodge t)) := by
      funext q
      apply PiLp.ext
      intro i
      rfl
    have hSum := (ht.add hs).const_smul (1 / 2 : ℝ)
    have hp : MemLp (read self) 2 μ := hPoint.symm ▸ hSum
    refine ⟨hp, ?_⟩
    change (1 / 2 : ℝ) • (ht.toLp (read t) + star (ht.toLp (read t))) = hp.toLp (read self)
    rw [hRead]
    calc
      _ = hSum.toLp ((1 / 2 : ℝ) • (read t + read (hodge t))) := by
        rw [MemLp.toLp_const_smul (1 / 2 : ℝ) (ht.add hs), MemLp.toLp_add ht hs]
      _ = hp.toLp (read self) :=
        hSum.toLp_congr hp (ae_of_all μ fun q => congrFun hPoint.symm q)⟩


end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualHodgeHasItsActualClosedL2Carrier
