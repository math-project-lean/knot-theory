import KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoCorrectedRowsAreTheActualRestrictionsOfHigherForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open private zero_order_restriction_from_one_read from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoCorrectedRowsAreTheActualRestrictionsOfHigherForcing
open private row0 row2 two_orders from
  KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLowAndReferenceRowsControlTheThreeJetTower

universe u

private theorem forcing_pair
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let Z := ASDLinearization.SourceSpace μ 1
    let Y := ASDLinearization.TargetSpace μ 1
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    ∀ (L B : P → NativeCoordinate 1 →L[ℝ] NativePointRows)
      (k : ℕ) (D : X 1 (k+1) →L[ℝ] X 2 k) (C M : X 1 k →L[ℝ] X 2 k)
      (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
      (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) →
      (∀ x : X 1 k, ∀ᵐ q ∂μ,
        row0 (R q ((C x).val 0 q)) = -row0 (B q (x.val 0 q)) ∧
        row2 (R q ((C x).val 0 q)) = row2 (B q (x.val 0 q))) →
      (∀ x : X 1 k, ∀ᵐ q ∂μ, R q ((M x).val 0 q) = L q (x.val 0 q)) →
      (∀ t : X 2 k, ∀ᵐ q ∂μ,
        (R₀ t).val 0 q = row0 (R q (t.val 0 q)) ∧
        (R₂ t).val 0 q = row2 (R q (t.val 0 q))) →
    let pack := fun t : X 0 k × X 2 k => (WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) t.1.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) t.2.val) : Y)
    ∃ F H : X 1 (k+1) × X 1 k →L[ℝ] X 0 k × X 2 k,
      ∀ (v : X 1 (k+1)) (y : X 1 k) (z : Z) (a b : Y), z 0 = y.val 0 →
      (∀ᵐ q ∂μ, row0 (R q (z 1 q) + B q (z 0 q)) =
        row0 (R q (v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) + B q (v.val 0 q)) ∧
        row2 (R q (z 1 q) + B q (z 0 q)) = 0) →
      (read a =ᵐ[μ] fun q => R q (z 1 q) + L q (z 0 q) + B q (z 0 q)) →
      (read b =ᵐ[μ] fun q => R q (z 1 q) + L q (z 0 q)) →
        a = pack (F (v,y)) ∧ b = pack (H (v,y)) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro μ X Z Y read s R L B k D C M R₀ R₂ hD hC hM hR pack
  let drop : X 1 (k+1) →L[ℝ] X 1 k :=
    ((actualOriginalJetRestriction S 1 k (k+1) (Nat.le_succ k)).comp
      (X 1 (k+1)).subtypeL).codRestrict (X 1 k) (fun v =>
        actual_original_jet_restriction_maps_sobolev_set S 1 k (k+1)
          (Nat.le_succ k) v.val v.property)
  have hdrop (v : X 1 (k+1)) : (drop v).val 0 = v.val 0 := by
    change actualOriginalJetRestriction S 1 k (k+1) (Nat.le_succ k) v.val 0 = _
    rw [actual_original_jet_restriction_value]
    rfl
  let i := ContinuousLinearMap.fst ℝ (X 1 (k+1)) (X 1 k)
  let j := ContinuousLinearMap.snd ℝ (X 1 (k+1)) (X 1 k)
  let A := (D.comp i - C.comp (drop.comp i)) + M.comp j
  let F := (R₀.comp A).prod (R₂.comp (M.comp j))
  let H := (R₀.comp (A + C.comp j)).prod (R₂.comp ((M-C).comp j))
  have hpack (a : Y) (u : X 0 k) (w : X 2 k)
      (h : ∀ᵐ q ∂μ, row0 (read a q) = u.val 0 q ∧ row2 (read a q) = w.val 0 q) :
      a = pack (u,w) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact zero_order_restriction_from_one_read S 0 k (WithLp.ofLp a).1 u.val
        (h.mono fun _ hq => hq.1.symm)
    · exact zero_order_restriction_from_one_read S 2 k (WithLp.ofLp a).2 w.val
        (h.mono fun _ hq => hq.2.symm)
  have plus (t u : X 2 k) : ∀ᵐ q ∂μ, (t+u).val 0 q = t.val 0 q + u.val 0 q :=
    Lp.coeFn_add (t.val 0) (u.val 0)
  have minus (t u : X 2 k) : ∀ᵐ q ∂μ, (t-u).val 0 q = t.val 0 q - u.val 0 q :=
    Lp.coeFn_sub (t.val 0) (u.val 0)
  refine ⟨F,H,?_⟩
  intro v y z a b hz h ha hb
  let u := D v - C (drop v) + M y
  have hu : ∀ᵐ q ∂μ,
      u.val 0 q = (D v).val 0 q - (C (drop v)).val 0 q + (M y).val 0 q := by
    filter_upwards [minus (D v) (C (drop v)),plus (D v - C (drop v)) (M y)] with q e hq
    exact hq.trans (congrArg (· + (M y).val 0 q) e)
  have pair : ∀ᵐ q ∂μ,
      (row0 (read a q) = (R₀ u).val 0 q ∧ row2 (read a q) = (R₂ (M y)).val 0 q) ∧
      (row0 (read b q) = (R₀ (u + C y)).val 0 q ∧
        row2 (read b q) = (R₂ (M y - C y)).val 0 q) := by
    filter_upwards [h,ha,hb,hD v,hC (drop v),hC y,hM y,
      hu,plus u (C y),minus (M y) (C y),
      hR u,hR (M y),hR (u + C y),hR (M y - C y)]
      with q hq aq bq dv cv cy my eu ep em ru rm rp rn
    change read a q = R q (z 1 q) + L q (z 0 q) + B q (z 0 q) at aq
    change read b q = R q (z 1 q) + L q (z 0 q) at bq
    change row0 (R q (z 1 q) + B q (z 0 q)) =
        row0 (R q (v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) + B q (v.val 0 q)) ∧
      row2 (R q (z 1 q) + B q (z 0 q)) = 0 at hq
    rw [hz,← dv] at hq
    rw [hdrop] at cv
    rw [aq,bq,hz,ru.1,rm.2,rp.1,rn.2,ep,em,eu]
    exact two_orders (s q) (L q) (B q) (v.val 0 q) (y.val 0 q)
      ((D v).val 0 q) (z 1 q) ((C (drop v)).val 0 q) ((C y).val 0 q)
      ((M y).val 0 q) hq.1 hq.2 cv.1 cy.1 cy.2 my
  exact ⟨hpack a (R₀ u) (R₂ (M y)) (pair.mono fun _ e => e.1),
    hpack b (R₀ (u+C y)) (R₂ (M y-C y)) (pair.mono fun _ e => e.2)⟩
private theorem step_bound.{v,w,z,a}
    {E : Type v} {F : Type w} {A : Type z} {B : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U : E × F →L[ℝ] A × B) (v : E) (y : F) :
    ‖y‖ + ‖(U (v,y)).1‖ + ‖(U (v,y)).2‖ ≤ (1 + 2*‖U‖) * (‖v‖ + ‖y‖) := by
  have h : ‖(v,y)‖ ≤ ‖v‖ + ‖y‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hu := (U.le_opNorm (v,y)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hf : ‖(U (v,y)).1‖ ≤ ‖U (v,y)‖ := le_max_left _ _
  have hs : ‖(U (v,y)).2‖ ≤ ‖U (v,y)‖ := le_max_right _ _
  linarith only [hf.trans hu,hs.trans hu,norm_nonneg v]

theorem native_tower :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let Y := ASDLinearization.TargetSpace μ 1
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let pack := fun (k : ℕ) (t : X 0 k × X 2 k) => (WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) t.1.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) t.2.val) : Y)
    ∀ (L B : P → NativeCoordinate 1 →L[ℝ] NativePointRows)
      (T T₀ : X 1 1 →L[ℝ] Y),
    (∀ z : X 1 1,
      read (T z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
    (∀ z : X 1 1,
      read (T₀ z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q)) →
    (∃ A : ℝ, 0 < A ∧ ∀ z : X 1 1, ‖z‖ ≤ A * (‖T z‖ + ‖z.val 0‖)) →
    (∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
      ∀ (y : X 1 k) (z : X 1 1) (f₀ : X 0 k) (f₂ : X 2 k),
        z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
        T₀ z = pack k (f₀,f₂) →
        ∀ w : X 1 (k+1), w.val 0 = y.val 0 →
          ‖w‖ ≤ C * (‖y‖ + ‖f₀‖ + ‖f₂‖)) →
    (∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (R q ((C x).val 0 q))).1 = -(WithLp.ofLp (B q (x.val 0 q))).1 ∧
          (WithLp.ofLp (R q ((C x).val 0 q))).2 = (WithLp.ofLp (B q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, R q ((M x).val 0 q) = L q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).2)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro μ X Y read s R pack L B T T₀ hT hT₀ hLow hUp hRows
  obtain ⟨A,hA,ha⟩ := hLow
  let drop (k : ℕ) (hk : k ≤ 3) : X 1 3 →L[ℝ] X 1 k :=
    ((actualOriginalJetRestriction S 1 k 3 hk).comp (X 1 3).subtypeL).codRestrict
      (X 1 k) (fun v => actual_original_jet_restriction_maps_sobolev_set S 1 k 3 hk v.val v.property)
  have first (k : ℕ) (hk : k ≤ 3) (v : X 1 3) : (drop k hk v).val 0 = v.val 0 := by
    change actualOriginalJetRestriction S 1 k 3 hk v.val 0 = _
    rw [actual_original_jet_restriction_value]
    rfl
  have second (k : ℕ) (hk : k < 3) (v : X 1 3) :
      (drop (k+1) hk v).val (⟨1,by omega⟩ : Fin (k+1+1)) = v.val 1 := by
    change actualOriginalJetRestriction S 1 (k+1) 3 hk v.val (⟨1,by omega⟩ : Fin (k+1+1)) = _
    rw [actual_original_jet_restriction_value]
    rfl
  have inj (x y : X 1 1) (h : x.val 0 = y.val 0) : x = y := by
    let enc (u : X 1 1) : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference.val.val S.nativeAdjoint 1 1 := ⟨u.val,u.property⟩
    have hh : enc x = enc y :=
      AdjointZeroJetFaithfulness.zeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume h
    exact Subtype.ext (congrArg Subtype.val hh)
  have rise (k : ℕ) :
      ∃ c : ℝ, 0 < c ∧ ∀ (y : X 1 k) (z : X 1 1) (w : X 1 (k+1))
        (t : X 0 k × X 2 k), z.val 0 = y.val 0 → w.val 0 = y.val 0 →
        (if k = 0 then T z else T₀ z) = pack k t →
        ‖w‖ ≤ c * (‖y‖ + ‖t.1‖ + ‖t.2‖) := by
    by_cases hk : k = 0
    · subst k
      let J0 := ASDDomains.JetSpace μ 0 0
      let J2 := ASDDomains.JetSpace μ 2 0
      let p0 := (actualOriginalJetRestriction S 0 0 0 le_rfl).comp (X 0 0).subtypeL
      let p2 := (actualOriginalJetRestriction S 2 0 0 le_rfl).comp (X 2 0).subtypeL
      let d : X 0 0 × X 2 0 →L[ℝ] Y :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ J0 J2).symm.toContinuousLinearMap.comp
          ((p0.comp (ContinuousLinearMap.fst ℝ _ _)).prod
            (p2.comp (ContinuousLinearMap.snd ℝ _ _)))
      refine ⟨A * (‖d‖ + 1),by positivity,?_⟩
      intro y z w t hz hw ht
      have htz : T z = d t := by
        rw [ite_eq_left rfl] at ht
        exact ht
      have hy : ‖z.val 0‖ ≤ ‖y‖ := by
        rw [hz]
        exact PiLp.norm_apply_le _ _
      have hsum : ‖t‖ ≤ ‖y‖ + ‖t.1‖ + ‖t.2‖ := by
        apply max_le <;> linarith only [norm_nonneg y,norm_nonneg t.1,norm_nonneg t.2]
      rw [inj w z (hw.trans hz.symm)]
      refine (ha z).trans ?_
      rw [htz,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA.le
      have hd := (d.le_opNorm t).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
      linarith only [hd,hy,norm_nonneg t.1,norm_nonneg t.2]
    · have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      obtain ⟨c,hc,H⟩ := hUp k hk'
      refine ⟨c,hc,?_⟩
      intro y z w t hz hw ht
      rw [ite_eq_right hk] at ht
      let u : X 1 1 := ⟨actualOriginalJetRestriction S 1 1 k hk' y.val,
        actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk' y.val y.property⟩
      have hu : u.val 0 = y.val 0 := by
        change actualOriginalJetRestriction S 1 1 k hk' y.val 0 = _
        rw [actual_original_jet_restriction_value]
        rfl
      have hz' := congrArg Subtype.val (inj z u (hz.trans hu.symm))
      exact H y z t.1 t.2 hz' ht w hw
  let Good (v : X 1 3) (z : X 1 1) := ∀ᵐ q ∂μ,
    row0 (R q (z.val 1 q) + B q (z.val 0 q)) =
      row0 (R q (v.val 1 q) + B q (v.val 0 q)) ∧
    row2 (R q (z.val 1 q) + B q (z.val 0 q)) = 0
  have step (k : ℕ) (hk : k < 3) :
      ∃ c : ℝ, 0 < c ∧ ∀ (v : X 1 3) (y : X 1 k) (z : X 1 1) (w : X 1 (k+1)),
        z.val 0 = y.val 0 → w.val 0 = y.val 0 → Good v z →
        ‖w‖ ≤ c * (‖v‖ + ‖y‖) := by
    obtain ⟨D,C,M,R₀,R₂,hD,hC,hM,hR⟩ := hRows k hk
    obtain ⟨F,H,hFH⟩ := forcing_pair S L B k D C M R₀ R₂ hD hC hM hR
    obtain ⟨c,hc,ht⟩ := rise k
    let U := if k = 0 then F else H
    let r := drop (k+1) hk
    refine ⟨c * (1 + 2 * ‖U‖) * (‖r‖ + 1),by positivity,?_⟩
    intro v y z w hz hw hv
    have hh : ∀ᵐ q ∂μ,
        row0 (R q (z.val 1 q) + B q (z.val 0 q)) =
          row0 (R q ((r v).val (⟨1,by omega⟩ : Fin (k+1+1)) q) + B q ((r v).val 0 q)) ∧
        row2 (R q (z.val 1 q) + B q (z.val 0 q)) = 0 := by
      dsimp only [r]
      rw [first,second]
      exact hv
    have hf := hFH (r v) y z.val (T z) (T₀ z) hz hh (hT z) (hT₀ z)
    have hpack : (if k = 0 then T z else T₀ z) = pack k (U (r v,y)) := by
      by_cases h : k = 0
      · simpa only [U,ite_eq_left h] using hf.1
      · simpa only [U,ite_eq_right h] using hf.2
    have hr : ‖r v‖ + ‖y‖ ≤ (‖r‖ + 1) * (‖v‖ + ‖y‖) := by
      linarith only [r.le_opNorm v,mul_nonneg (norm_nonneg r) (norm_nonneg y),norm_nonneg v]
    calc
      _ ≤ c * (‖y‖ + ‖(U (r v,y)).1‖ + ‖(U (r v,y)).2‖) := ht y z w _ hz hw hpack
      _ ≤ c * ((1 + 2 * ‖U‖) * (‖r v‖ + ‖y‖)) :=
        mul_le_mul_of_nonneg_left (step_bound U _ _) hc.le
      _ ≤ c * ((1 + 2 * ‖U‖) * ((‖r‖ + 1) * (‖v‖ + ‖y‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) hc.le
      _ = _ := by ring
  obtain ⟨c0,hc0,t0⟩ := step 0 (by decide)
  obtain ⟨c1,hc1,t1⟩ := step 1 (by decide)
  obtain ⟨c2,hc2,t2⟩ := step 2 (by decide)
  refine ⟨c2 * (1 + c1 * (1 + c0)),by positivity,?_⟩
  intro v w z hz hv
  let y₀ := drop 0 (by decide) w
  let y₂ := drop 2 (by decide) w
  have h₀ : y₀.val 0 = w.val 0 := first _ _ _
  have h₂ : y₂.val 0 = w.val 0 := first _ _ _
  have e : ‖y₀‖ = ‖w.val 0‖ := by
    rw [← h₀]
    have hi : ⟪y₀,y₀⟫_ℝ = ⟪y₀.val 0,y₀.val 0⟫_ℝ := by
      change ⟪y₀.val,y₀.val⟫_ℝ = _
      rw [PiLp.inner_apply,Fin.sum_univ_one]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
    exact le_antisymm (le_of_sq_le_sq hi.le (norm_nonneg _))
      (le_of_sq_le_sq hi.ge (norm_nonneg _))
  have u0 := t0 v y₀ z z (hz.trans h₀.symm) (hz.trans h₀.symm) hv
  rw [e] at u0
  have u1 := t1 v z z y₂ rfl (h₂.trans hz.symm) hv
  have u2 := t2 v y₂ z w (hz.trans h₂.symm) h₂.symm hv
  have a : ‖v‖ + ‖z‖ ≤ (1+c0) * (‖v‖ + ‖w.val 0‖) := by
    linarith only [u0,norm_nonneg (w.val 0)]
  have b : ‖v‖ + ‖y₂‖ ≤ (1 + c1 * (1+c0)) * (‖v‖ + ‖w.val 0‖) := by
    linarith only [u1,mul_le_mul_of_nonneg_left a hc1.le,norm_nonneg (w.val 0)]
  rw [mul_assoc c2]
  exact u2.trans (mul_le_mul_of_nonneg_left b hc2.le)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let X := originalNativeSobolevSubmodule S
    let Y := ASDLinearization.TargetSpace μ 1
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let pack := fun (k : ℕ) (t : X 0 k × X 2 k) => (WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) t.1.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) t.2.val) : Y)
    ∀ (L B : P → NativeCoordinate 1 →L[ℝ] NativePointRows)
      (T T₀ : X 1 1 →L[ℝ] Y),
    (∀ z : X 1 1,
      read (T z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
    (∀ z : X 1 1,
      read (T₀ z) =ᵐ[μ] fun q => R q (z.val 1 q) + L q (z.val 0 q)) →
    (∃ A : ℝ, 0 < A ∧ ∀ z : X 1 1, ‖z‖ ≤ A * (‖T z‖ + ‖z.val 0‖)) →
    (∀ (k : ℕ) (hk : 1 ≤ k), ∃ C : ℝ, 0 < C ∧
      ∀ (y : X 1 k) (z : X 1 1) (f₀ : X 0 k) (f₂ : X 2 k),
        z.val = actualOriginalJetRestriction S 1 1 k hk y.val →
        T₀ z = pack k (f₀,f₂) →
        ∀ w : X 1 (k+1), w.val 0 = y.val 0 →
          ‖w‖ ≤ C * (‖y‖ + ‖f₀‖ + ‖f₂‖)) →
    (∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (R q ((C x).val 0 q))).1 = -(WithLp.ofLp (B q (x.val 0 q))).1 ∧
          (WithLp.ofLp (R q ((C x).val 0 q))).2 = (WithLp.ofLp (B q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, R q ((M x).val 0 q) = L q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (R q (t.val 0 q))).2)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖) := native_tower.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLowAndReferenceRowsControlTheThreeJetTower
