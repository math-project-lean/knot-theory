import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualSobolev
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E01NativeReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeCompactTestStages NativeSobolevCompletion

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def boundaryCompactStage
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) :
    Submodule ℝ (BoundaryActualCore.Core S hS side) :=
  nativeChartStage (BoundaryActualTransport.transport S hS side) i Q

private def boundaryColorRead : HilbertSU2 →L[ℝ] NativeE 3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun z => WithLp.toLp 2 (fun a : Fin 3 => FixedCone.colorCoordinate a z)
       map_add' := by
         intro x y
         apply PiLp.ext
         intro a
         exact (FixedCone.colorCoordinate a).map_add x y
       map_smul' := by
         intro r x
         apply PiLp.ext
         intro a
         exact (FixedCone.colorCoordinate a).map_smul r x } : HilbertSU2 →ₗ[ℝ] NativeE 3)

private def boundarySlot (j : Fin 4) : BoundaryActualTransport.Fiber →L[ℝ] HilbertSU2 :=
  Fin.cases (ContinuousLinearMap.fst ℝ HilbertSU2 (BoundaryI01Atlas.E3 →L[ℝ] HilbertSU2))
    (fun a : Fin 3 =>
      (ContinuousLinearMap.apply ℝ HilbertSU2 (EuclideanSpace.basisFun (Fin 3) ℝ a)).comp
        (ContinuousLinearMap.snd ℝ HilbertSU2 (BoundaryI01Atlas.E3 →L[ℝ] HilbertSU2))) j

def boundaryCompactProbe
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (BoundaryActualAtlas.atlas S hS side).domain i)
    (j : Fin 4) :
    boundaryCompactStage S hS side i Q →ₗ[ℝ] testStage 3 3 Q := by
  let C := boundaryColorRead.comp (boundarySlot j)
  have hzero (t : boundaryCompactStage S hS side i Q) (x : BoundaryI01Atlas.E3)
      (hx : x ∉ Q) : C (t.val.val i x) = 0 := by
    rw [t.property.1 x hx, map_zero]
  refine
    { toFun := fun t => ⟨fun x => C (t.val.val i x),
          contDiff_of_compact_inside ((BoundaryActualAtlas.atlas S hS side).domain_open i)
            hQ hQU _ (C.contDiff.comp_contDiffOn (t.val.property.1 i)) (hzero t), hzero t⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    apply Subtype.ext
    funext x
    exact C.map_add (s.val.val i x) (t.val.val i x)
  · intro c t
    apply Subtype.ext
    funext x
    exact C.map_smul c (t.val.val i x)

private def topologyFromLiteralProbes {W : Type*} [AddCommGroup W] [Module ℝ W]
    {Q : Set BoundaryI01Atlas.E3} (hQ : IsCompact Q) (Z : Submodule ℝ W)
    (φ : Fin 4 → Z →ₗ[ℝ] testStage 3 3 Q) : TopologicalSpace Z :=
  (show SeminormFamily ℝ Z (ℕ × Fin 4) from
    fun p => (compactJetSeminorm (r := 3) hQ p.1).comp (φ p.2)).moduleFilterBasis.topology

def boundaryCompactStageTopology
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3)
    (hQ : IsCompact Q) (hQU : Q ⊆ (BoundaryActualAtlas.atlas S hS side).domain i) :
    TopologicalSpace (boundaryCompactStage S hS side i Q) :=

  by
    let W := BoundaryActualCore.Core S hS side
    let Z : Submodule ℝ W := boundaryCompactStage S hS side i Q
    let φ (j : Fin 4) : Z →ₗ[ℝ] testStage 3 3 Q :=
      boundaryCompactProbe S hS side i Q hQ hQU j
    change TopologicalSpace Z
    exact topologyFromLiteralProbes (W := W) hQ Z φ


private theorem finiteProbe_continuous {E V : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ ι : Type*} [Fintype ι] (p : SeminormFamily ℝ E κ) (hp : WithSeminorms p)
    (f : E →ₗ[ℝ] V) (j : ι → κ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * ∑ a : ι, p (j a) x) : Continuous f := by
  classical
  let t : Finset κ := Finset.univ.image j
  apply hp.continuous_normedSpace_rng V f
  refine ⟨t,⟨C * Fintype.card ι,mul_nonneg hC (Nat.cast_nonneg _)⟩,?_⟩
  intro x
  change ‖f x‖ ≤ (C * (Fintype.card ι : ℝ)) * (t.sup p) x
  have hb (a : ι) : p (j a) ≤ t.sup p := Finset.le_sup (Finset.mem_image_of_mem j (Finset.mem_univ a))
  calc
    _ ≤ _ := hf x
    _ ≤ C * ∑ _ : ι, (t.sup p) x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hb a x)) hC
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem denseApprox {E V : Type*} [PseudoMetricSpace V]
    (J : E → V) (hJ : DenseRange J) (v : V) :
    ∃ a : ℕ → E, Tendsto (fun n => J (a n)) atTop (𝓝 v) := by
  classical
  have h (n : ℕ) : ∃ a, dist (J a) v < (1 : ℝ) / ((n : ℝ) + 1) := by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hJ v ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    exact ⟨a, by first | exact ha | simpa only [dist_comm] using ha⟩
  choose a ha using h
  refine ⟨a,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (ha n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem readback_injective {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : E →ₗ[ℝ] V) (hJ : DenseRange J) :
    Function.Injective (fun F : V →L[ℝ] ℝ => F.toLinearMap.comp J) := by
  intro F H h
  ext v
  obtain ⟨a,ha⟩ := denseApprox J hJ v
  have hEq (n : ℕ) : F (J (a n)) = H (J (a n)) :=
    LinearMap.congr_fun h (a n)
  have hF : Tendsto (fun n => F (J (a n))) atTop (𝓝 (F v)) := (F.continuous.tendsto _).comp ha
  have hH₀ : Tendsto (fun n => H (J (a n))) atTop (𝓝 (H v)) := (H.continuous.tendsto v).comp ha
  have hH : Tendsto (fun n => F (J (a n))) atTop (𝓝 (H v)) := by
    simpa only [hEq] using hH₀
  exact tendsto_nhds_unique hF hH

private theorem norm_le_iff_tests {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : E →ₗ[ℝ] V) (hJ : DenseRange J)
    (F : V →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ‖F‖ ≤ C ↔ ∀ a : E, ‖F (J a)‖ ≤ C * ‖J a‖ := by
  constructor
  · intro hh a
    exact (F.le_opNorm (J a)).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  · intro hh
    apply F.opNorm_le_bound hC
    intro v
    obtain ⟨a,ha⟩ := denseApprox J hJ v
    have hF : Tendsto (fun n => F (J (a n))) atTop (𝓝 (F v)) := (F.continuous.tendsto _).comp ha
    exact le_of_tendsto_of_tendsto hF.norm (tendsto_const_nhds.mul ha.norm)
      (Eventually.of_forall fun n => hh (a n))

private theorem opNorm_unit_test_sup {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : E →ₗ[ℝ] V) (hJ : DenseRange J)
    (F : V →L[ℝ] ℝ) :
    ‖F‖ = sSup {r : ℝ | ∃ a : E, ‖J a‖ ≤ 1 ∧ r = ‖F (J a)‖} := by
  let B : Set ℝ := {r : ℝ | ∃ a : E, ‖J a‖ ≤ 1 ∧ r = ‖F (J a)‖}
  have h0 : (0 : ℝ) ∈ B := ⟨0,by simp,by simp⟩
  have hu : ∀ r ∈ B, r ≤ ‖F‖ := by
    rintro r ⟨a,ha,rfl⟩
    exact (F.le_opNorm (J a)).trans (by nlinarith only [norm_nonneg F, ha])
  have hb : BddAbove B := ⟨‖F‖,hu⟩
  have hs : 0 ≤ sSup B := le_csSup hb h0
  apply le_antisymm _ (csSup_le ⟨0,h0⟩ hu)
  apply (norm_le_iff_tests J hJ F _ hs).mpr
  intro a
  by_cases hz : ‖J a‖ = 0
  · rw [hz, mul_zero]
    exact (F.le_opNorm (J a)).trans (by rw [hz,mul_zero])
  · have hp : 0 < ‖J a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let a' : E := (‖J a‖⁻¹ : ℝ) • a
    have hJ' : ‖J a'‖ ≤ 1 := by
      change ‖J ((‖J a‖⁻¹ : ℝ) • a)‖ ≤ 1
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hz]
    have hv : ‖F (J a')‖ ≤ sSup B := le_csSup hb ⟨a',hJ',rfl⟩
    have hv' : ‖J a‖⁻¹ * ‖F (J a)‖ ≤ sSup B := by
      simpa only [a',map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)] using hv
    rw [← div_eq_inv_mul] at hv'
    exact (div_le_iff₀ hp).mp hv'

private theorem extend_bounded_core {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : PreInnerProductSpace.Core ℝ E) (T : E →ₗ[ℝ] ℝ) (C : ℝ)
    (hT : ∀ a : E, ‖T a‖ ≤ C * ‖coreInsertion G a‖) :
    ∃ F : completedCore G →L[ℝ] ℝ, F.toLinearMap.comp (coreInsertion G) = T := by
  classical
  let Q := constructedNullQuotient G
  let Qm : E →ₗ[ℝ] Q := constructedQuotientLinearMap G
  let ι (q : Q) : UniformSpace.Completion Q := q
  have hJ (a : E) : ‖coreInsertion G a‖ = ‖Qm a‖ := UniformSpace.Completion.norm_coe _
  have hB (a : E) : ‖T a‖ ≤ C * ‖Qm a‖ := hJ a ▸ hT a
  have hFib (a b : E) (hab : Qm a = Qm b) : T a = T b := by
    have h := hB (a-b)
    rw [map_sub,map_sub,hab,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hSurj : Function.Surjective Qm := constructedQuotientLinearMap_surjective G
  choose r hr using hSurj
  let fₗ : Q →ₗ[ℝ] ℝ :=
    { toFun := fun q => T (r q)
      map_add' := by
        intro x y
        have h : Qm (r (x+y)) = Qm (r x+r y) := by rw [hr,map_add,hr,hr]
        exact (hFib _ _ h).trans (map_add T _ _)
      map_smul' := by
        intro c x
        have h : Qm (r (c • x)) = Qm (c • r x) := by rw [hr,map_smul,hr]
        exact (hFib _ _ h).trans (map_smul T _ _) }
  have hfB (q : Q) : ‖fₗ q‖ ≤ C * ‖q‖ := by
    change ‖T (r q)‖ ≤ _
    simpa only [hr] using hB (r q)
  let f : Q →L[ℝ] ℝ := fₗ.mkContinuous C hfB
  let e : UniformSpace.Completion Q → ℝ := UniformSpace.Completion.extension f
  have hce : Continuous e :=
    (UniformSpace.Completion.uniformContinuous_extension (f := (f : Q → ℝ))).continuous
  have he (q : Q) : e (ι q) = f q := UniformSpace.Completion.extension_coe f.uniformContinuous q
  have hDense : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hAdd (x y : UniformSpace.Completion Q) : e (x+y) = e x + e y := by
    obtain ⟨a,ha⟩ := denseApprox ι hDense x
    obtain ⟨b,hb⟩ := denseApprox ι hDense y
    have hL : Tendsto (fun n => e (ι (a n) + ι (b n))) atTop (𝓝 (e (x+y))) :=
      (hce.tendsto _).comp (ha.add hb)
    have hR : Tendsto (fun n => e (ι (a n)) + e (ι (b n))) atTop (𝓝 (e x+e y)) :=
      ((hce.tendsto _).comp ha).add ((hce.tendsto _).comp hb)
    have hEq (n : ℕ) : e (ι (a n) + ι (b n)) = e (ι (a n)) + e (ι (b n)) := by
      change e ((a n : UniformSpace.Completion Q) + (b n : UniformSpace.Completion Q)) = _
      rw [← UniformSpace.Completion.coe_add, show ((a n + b n : Q) : UniformSpace.Completion Q) =
        ι (a n + b n) from rfl,he,he,he,map_add]
    exact tendsto_nhds_unique hL (by simpa only [hEq] using hR)
  have hSmul (c : ℝ) (x : UniformSpace.Completion Q) : e (c • x) = c • e x := by
    obtain ⟨a,ha⟩ := denseApprox ι hDense x
    have hL : Tendsto (fun n => e (c • ι (a n))) atTop (𝓝 (e (c • x))) :=
      (hce.tendsto _).comp (ha.const_smul c)
    have hR : Tendsto (fun n => c • e (ι (a n))) atTop (𝓝 (c • e x)) :=
      ((hce.tendsto _).comp ha).const_smul c
    have hEq (n : ℕ) : e (c • ι (a n)) = c • e (ι (a n)) := by
      change e (c • (a n : UniformSpace.Completion Q)) = _
      rw [← UniformSpace.Completion.coe_smul,show ((c • a n : Q) : UniformSpace.Completion Q) =
        ι (c • a n) from rfl,he,he,map_smul]
    exact tendsto_nhds_unique hL (by simpa only [hEq] using hR)
  let F : completedCore G →L[ℝ] ℝ :=
    ⟨{ toFun := e, map_add' := hAdd, map_smul' := hSmul },hce⟩
  refine ⟨F,?_⟩
  ext a
  change e (ι (Qm a)) = T a
  rw [he]
  exact hFib _ _ (hr (Qm a))

private theorem reconstruct_unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : PreInnerProductSpace.Core ℝ E) (T : E →ₗ[ℝ] ℝ)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E, ‖T a‖ ≤ C * ‖coreInsertion G a‖) :
    ∃! F : completedCore G →L[ℝ] ℝ, F.toLinearMap.comp (coreInsertion G) = T := by
  obtain ⟨C,_,hC⟩ := hT
  obtain ⟨F,hF⟩ := extend_bounded_core G T C hC
  exact ⟨F,hF,fun V hV => readback_injective _ (coreInsertion_denseRange G) (hV.trans hF.symm)⟩

private theorem complete_negative_dual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : PreInnerProductSpace.Core ℝ E)
    (P : (completedCore G →L[ℝ] ℝ) → Prop) (hP : ∀ F, P F) :
    let J := coreInsertion G
    let R (F : completedCore G →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ := F.toLinearMap.comp J
    Function.Injective R ∧
      (∀ (F : completedCore G →L[ℝ] ℝ) (t : E), R F t = F (J t)) ∧
      (∀ F, P F) ∧
      (∀ (F : completedCore G →L[ℝ] ℝ) (C : ℝ), 0 ≤ C →
        (‖F‖ ≤ C ↔ ∀ t : E, ‖R F t‖ ≤ C * ‖J t‖)) ∧
      (∀ F : completedCore G →L[ℝ] ℝ, ‖F‖ = sSup {r : ℝ | ∃ t : E, ‖J t‖ ≤ 1 ∧ r = ‖R F t‖}) ∧
      (∀ T : E →ₗ[ℝ] ℝ, (∃ C : ℝ, 0 ≤ C ∧ ∀ t : E, ‖T t‖ ≤ C * ‖J t‖) →
        ∃! F : completedCore G →L[ℝ] ℝ, R F = T) := by
  intro J R
  have hJ : DenseRange J := coreInsertion_denseRange G
  exact ⟨readback_injective J hJ, fun _ _ => rfl, hP, fun F C hC => norm_le_iff_tests J hJ F C hC,
    fun F => opNorm_unit_test_sup J hJ F, fun T hT => reconstruct_unique G T hT⟩


private theorem listBound {α V : Type*} [NormedAddCommGroup V]
    (ts : List α) (f : α → V) (b : α → ℝ) (D : ℝ)
    (h : ∀ t ∈ ts, ‖f t‖ ≤ b t * D) : ‖(ts.map f).sum‖ ≤ (ts.map b).sum * D := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h t (by simp)) (ih (fun a ha => h a (by simp [ha]))))

private theorem listNonneg {α : Type*} (ts : List α) (b : α → ℝ)
    (h : ∀ t ∈ ts, 0 ≤ b t) : 0 ≤ (ts.map b).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (h t (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem diagonal_algebra_bound {ι J : Type*} [Fintype ι] [Fintype J]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (P : ι → ι → J → ℝ) (T : ι → V)
    (hp : ∀ a b j, |P a b j| ≤ M) (ht : ∀ a, ‖T a‖ ≤ L) :
    (∑ a : ι, ∑ b : ι, (∏ j : J, P a b j) * inner ℝ (T a) (T b)) ≤
      (Fintype.card ι : ℝ)^2 * M^(Fintype.card J) * L^2 := by
  classical
  have h (a b : ι) : (∏ j : J, P a b j) * inner ℝ (T a) (T b) ≤
      M^(Fintype.card J) * L^2 := by
    have hprod : |∏ j : J, P a b j| ≤ M^(Fintype.card J) := by
      have hbaux (s : Finset J) : |∏ j ∈ s, P a b j| ≤ ∏ _j ∈ s, M := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs,Finset.prod_insert hjs,abs_mul]
          exact mul_le_mul (hp a b j) ih (abs_nonneg _) hM
      simpa only [Finset.prod_const,Finset.card_univ] using hbaux (Finset.univ : Finset J)
    have hij : |inner ℝ (T a) (T b)| ≤ L^2 :=
      (abs_real_inner_le_norm _ _).trans (by rw [pow_two]; exact mul_le_mul (ht a) (ht b) (norm_nonneg _) hL)
    calc
      _ ≤ |_ * _| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul hprod hij (abs_nonneg _) (pow_nonneg hM _)
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, M^(Fintype.card J) * L^2 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring


private theorem continuousFromLiteralProbes {W H : Type*}
    [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : Set BoundaryI01Atlas.E3} (hQ : IsCompact Q) (Z : Submodule ℝ W)
    (φ : Fin 4 → Z →ₗ[ℝ] testStage 3 3 Q) (J : W →ₗ[ℝ] H)
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z : Z, ‖J z.val‖ ≤ C * ∑ j : Fin 4, jetMax m (φ j z)) :
    letI := topologyFromLiteralProbes hQ Z φ
    Continuous (fun z : Z => J z.val) := by
  letI : TopologicalSpace Z := topologyFromLiteralProbes hQ Z φ
  let p : SeminormFamily ℝ Z (ℕ × Fin 4) := fun a =>
    (compactJetSeminorm (r := 3) hQ a.1).comp (φ a.2)
  have hp : WithSeminorms p := ⟨rfl⟩
  exact finiteProbe_continuous p hp (J.comp Z.subtype) (fun j : Fin 4 => (m,j)) C hC h

private theorem boundaryStage_continuous_from_bound
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (BoundaryActualAtlas.atlas S hS side).domain i)
    (circle0 : Circle) (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z : boundaryCompactStage S hS side i Q,
      ‖BoundaryActualSobolev.hmInsertion S hS side circle0 m z.val‖ ≤ C *
        ∑ j : Fin 4, jetMax m (boundaryCompactProbe S hS side i Q hQ hQU j z)) :
    letI := boundaryCompactStageTopology S hS side i Q hQ hQU
    Continuous (fun z : boundaryCompactStage S hS side i Q =>
      BoundaryActualSobolev.hmInsertion S hS side circle0 m z.val) := by
  let W := BoundaryActualCore.Core S hS side
  let H := BoundaryActualSobolev.Hm S hS side circle0 m
  let Z : Submodule ℝ W := boundaryCompactStage S hS side i Q
  let φ (j : Fin 4) : Z →ₗ[ℝ] testStage 3 3 Q :=
    boundaryCompactProbe S hS side i Q hQ hQU j
  let J : W →ₗ[ℝ] H := BoundaryActualSobolev.hmInsertion S hS side circle0 m
  have h' : ∀ z : Z, ‖J z.val‖ ≤ C * ∑ j : Fin 4, jetMax m (φ j z) := h
  letI : TopologicalSpace Z := topologyFromLiteralProbes (W := W) hQ Z φ
  have ht : Continuous (fun z : Z => J z.val) :=
    continuousFromLiteralProbes (W := W) (H := H) hQ Z φ J m C hC h'
  exact ht


private abbrev E := BoundaryI01Atlas.E3

private def reverseBasisTuple (d n : ℕ) (a : Fin n → Fin d) : Fin n → NativeE d :=
  fun i => EuclideanSpace.basisFun (Fin d) ℝ (a i.rev)

private theorem reverseBasisTuple_snoc (d n : ℕ) (a : Fin n → Fin d) (j : Fin d) :
    reverseBasisTuple d (n+1) (Fin.snoc a j) =
      Fin.cons (EuclideanSpace.basisFun (Fin d) ℝ j) (reverseBasisTuple d n a) := by
  funext i
  simp only [reverseBasisTuple,Fin.snoc_rev]
  exact Fin.cases rfl (fun _ => rfl) i

universe v w z
private abbrev Y := HilbertSU2
private abbrev EndY := Y →L[ℝ] Y
private abbrev basisVec (j : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ j
private abbrev basisCoord (j : Fin 3) : E →L[ℝ] ℝ :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord j).toContinuousLinearMap
private abbrev Tensor (q : ℕ) := NativeOrdered 3 q Y
private structure OrdinaryTerm (q : ℕ) where
  order : ℕ
  slots : Fin (q+order) → Fin 3
  coefficient : E → EndY

private def outerWord {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    List (Fin 3) → (E → Z) → E → Z
  | [], f => f
  | j :: js, f => fun x => fderiv ℝ (outerWord js f) x (basisVec j)

private theorem flatSum {ι : Type v} {κ : Type w} (s : List ι) (p : ι → List κ) (f : κ → Y) :
    ((s.flatMap p).map f).sum = (s.map fun i => ((p i).map f).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.map_append, List.sum_append, ih]

private theorem sumOfFn {n : ℕ} (f : Fin n → Y) :
    (List.ofFn f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem hasFDeriv_list {ι : Type v} (ts : List ι) (p : ι → E → Y) (x : E)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    HasFDerivAt (fun y => (ts.map fun t => p t y).sum)
      (ts.map fun t => fderiv ℝ (p t) x).sum x := by
  induction ts with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0:Y)))
  | cons a ts ih =>
    have ha := (h a (List.mem_cons_self ..)).hasFDerivAt
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ha.add ht

private theorem deriv_list {ι : Type v} (ts : List ι) (p : ι → E → Y) (x e : E)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    fderiv ℝ (fun y => (ts.map fun t => p t y).sum) x e =
      (ts.map fun t => fderiv ℝ (p t) x e).sum := by
  rw [(hasFDeriv_list ts p x h).fderiv]
  clear h
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [ih]

private theorem deriv_apply (B : E → EndY) (G : E → Y) (x e : E)
    (hB : DifferentiableAt ℝ B x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun y => B y (G y)) x e =
      (fderiv ℝ B x e) (G x) + B x (fderiv ℝ G x e) := by
  rw [(hB.hasFDerivAt.clm_apply hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

private structure CovariantTerm (q : ℕ) where
  order : ℕ
  slots : Fin q → Fin 3
  derivativeSlots : Fin order → Fin 3
  coefficient : E → EndY

private abbrev slot (f : E → Y) (n : ℕ) (j : Fin n → Fin 3) : E → Y :=
  fun x => iteratedFDeriv ℝ n f x (reverseBasisTuple 3 n j)

private theorem local_iterated_diff {f : E → Y} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
  have hwithin : DifferentiableAt ℝ (iteratedFDerivWithin ℝ n f U) x :=
    ((hf.differentiableOn_iteratedFDerivWithin (m := n)
      (by exact_mod_cast (ENat.coe_lt_top n)) hU.uniqueDiffOn) x hx).differentiableAt
        (hU.mem_nhds hx)
  have hgerm : iteratedFDerivWithin ℝ n f U =ᶠ[𝓝 x] iteratedFDeriv ℝ n f :=
    Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => iteratedFDerivWithin_of_isOpen n hU hy)
  exact hwithin.congr_of_eventuallyEq hgerm.symm

private theorem local_slot_step {f : E → Y} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin 3) (b : Fin 3)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (slot f n j) x (basisVec b) = slot f (n+1) (Fin.snoc j b) x := by
  unfold slot
  rw [fderiv_orderedEvaluation _ x _ (local_iterated_diff hU hf n hx),
    reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left] <;> rfl


private theorem local_slot_diff {f : E → Y} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin 3) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (slot f n j) x :=
  (orderedEvaluation (V := Y) (reverseBasisTuple 3 n j)).differentiableAt.comp x
      (local_iterated_diff hU hf n hx)

private theorem clm_list_sum {ι : Type v} (A : EndY) (ts : List ι) (f : ι → Y) :
    A ((ts.map f).sum) = (ts.map fun t => A (f t)).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons,map_add,ih]

section FiniteCoefficientAlgebra
variable {Src : Type v} {q : ℕ} {U : Set E}
variable (hU : IsOpen U)
variable (G : Src → (r : ℕ) → (Fin (q+r) → Fin 3) → E → Y)
variable (hG : ∀ s r b, ContDiffOn ℝ ∞ (G s r b) U)
variable (colour : Fin 3 → E → EndY) (gamma : Fin 3 → Fin 3 → Fin 3 → E → ℝ)
variable (hCol : ∀ j, ContDiffOn ℝ ∞ (colour j) U)
variable (hGamma : ∀ j k t, ContDiffOn ℝ ∞ (gamma j k t) U)
variable (dG : ∀ (s : Src) (r : ℕ) (b : Fin (q+r) → Fin 3) (j : Fin 3) (x : E),
    x ∈ U → fderiv ℝ (G s r b) x (basisVec j) =
      G s (r+1) (Fin.cons j b) x - colour j x (G s r b x) +
      ∑ k : Fin (q+r), ∑ t : Fin 3, gamma j (b k) t x • G s r (Function.update b k t) x)

include hU G hG colour gamma hCol hGamma dG

private theorem finite_covariant_expansion (n : ℕ) (a : Fin (q+n) → Fin 3) :
    ∃ ts : List (CovariantTerm q),
      (∀ t ∈ ts, t.order ≤ n ∧ ContDiffOn ℝ ∞ t.coefficient U) ∧
      ∀ (s : Src) (x : E), x ∈ U →
        G s n a x =
          (ts.map (fun t => t.coefficient x
            (iteratedFDeriv ℝ t.order (G s 0 t.slots) x
              (reverseBasisTuple 3 t.order t.derivativeSlots)))).sum := by
  classical
  let e := basisVec
  let E₀ (s : Src) (t : CovariantTerm q) : E → Y :=
    slot (G s 0 t.slots) t.order t.derivativeSlots
  let Eval (s : Src) (t : CovariantTerm q) (x : E) : Y :=
    t.coefficient x (E₀ s t x)
  let post (A : E → EndY) (t : CovariantTerm q) :
      CovariantTerm q :=
    ⟨t.order,t.slots,t.derivativeSlots,fun x => (A x).comp (t.coefficient x)⟩
  let negGam (j k t : Fin 3) (x : E) : EndY :=
    -(gamma j k t x • ContinuousLinearMap.id ℝ Y)
  have hNeg (j k t : Fin 3) : ContDiffOn ℝ ∞ (negGam j k t) U :=
    ((hGamma j k t).smul contDiffOn_const).neg
  let step (j : Fin 3) (t : CovariantTerm q) :
      List (CovariantTerm q) :=
    [⟨t.order,t.slots,t.derivativeSlots,fun x => fderiv ℝ t.coefficient x (e j)⟩,
     ⟨t.order+1,t.slots,Fin.snoc t.derivativeSlots j,t.coefficient⟩]
  have hStepGood (j : Fin 3) (t : CovariantTerm q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (r : CovariantTerm q)
      (hr : r ∈ step j t) :
      r.order ≤ t.order+1 ∧ ContDiffOn ℝ ∞ r.coefficient U := by
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr
    · subst r
      exact ⟨Nat.le_succ _, (hB.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
    · subst r
      exact ⟨le_rfl,hB⟩
  have hStepEval (s : Src) (j : Fin 3) (t : CovariantTerm q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (x : E) (hx : x ∈ U) :
      fderiv ℝ (Eval s t) x (e j) = ((step j t).map (fun r => Eval s r x)).sum := by
    have hBd : DifferentiableAt ℝ t.coefficient x :=
      (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hEd : DifferentiableAt ℝ (E₀ s t) x :=
      local_slot_diff hU (hG s 0 t.slots) t.order t.derivativeSlots hx
    have hD : fderiv ℝ (Eval s t) x (e j) =
        (fderiv ℝ t.coefficient x (e j)) (E₀ s t x) +
          t.coefficient x (fderiv ℝ (E₀ s t) x (e j)) :=
      deriv_apply t.coefficient (E₀ s t) x (e j) hBd hEd
    have hT : fderiv ℝ (E₀ s t) x (e j) =
        slot (G s 0 t.slots) (t.order+1) (Fin.snoc t.derivativeSlots j) x :=
      local_slot_step hU (hG s 0 t.slots) t.order t.derivativeSlots j hx
    rw [hD,hT]
    simp only [step,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Eval,E₀]
  have hPost (s : Src) (A : E → EndY) (ts : List (CovariantTerm q)) (x : E) :
      ((ts.map (post A)).map (fun r => Eval s r x)).sum =
        (A x) ((ts.map (fun t => Eval s t x)).sum) := by
    rw [clm_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rfl
  induction n with
  | zero =>
    let t : CovariantTerm q :=
      ⟨0,a,Fin.elim0,fun _ => ContinuousLinearMap.id ℝ Y⟩
    refine ⟨[t],?_,?_⟩
    · intro r hr
      have he : r = t := List.mem_singleton.mp hr
      subst r
      exact ⟨le_rfl,contDiffOn_const⟩
    · intro s x hx
      change G s 0 a x = ([t].map fun r => Eval s r x).sum
      simp [t,Eval,E₀,slot,iteratedFDeriv_zero_apply]
  | succ n ih =>
    let j : Fin 3 := a 0
    let a₀ : Fin (q+n) → Fin 3 := Fin.tail a
    have hcons : (Fin.cons j a₀ : Fin ((q+n)+1) → Fin 3) = a := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cons_zero,j]
      · simp only [Fin.cons_succ,a₀,Fin.tail]
    obtain ⟨ts,hAll,hRep⟩ := ih a₀
    choose tup hUpdAll hUpdRep using
      fun (k : Fin (q+n)) (t : Fin 3) => ih (Function.update a₀ k t)
    let dts := ts.flatMap (step j)
    let cts := ts.map (post (colour j))
    let oneGam (k : Fin (q+n)) (t : Fin 3) := (tup k t).map (post (negGam j (a₀ k) t))
    let gts := (List.ofFn fun k : Fin (q+n) => k).flatMap
      (fun k => (List.ofFn fun t : Fin 3 => t).flatMap (oneGam k))
    refine ⟨dts ++ cts ++ gts,?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hdc | hg
      · rcases List.mem_append.mp hdc with hd | hc
        · obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hd
          obtain ⟨ho,hsm⟩ := hStepGood j t (hAll t ht).2 r hr
          exact ⟨ho.trans (Nat.succ_le_succ (hAll t ht).1),hsm⟩
        · obtain ⟨t,ht,hr⟩ := List.mem_map.mp hc
          subst r
          exact ⟨(hAll t ht).1.trans (Nat.le_succ _),
            (hCol j).clm_comp (hAll t ht).2⟩
      · obtain ⟨k,_,hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨l,_,hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨t,ht,hr⟩ := List.mem_map.mp hg
        subst r
        exact ⟨(hUpdAll k l t ht).1.trans (Nat.le_succ _),
          (hNeg j (a₀ k) l).clm_comp (hUpdAll k l t ht).2⟩
    · intro s x hx
      have hp (y : E) (hy : y ∈ U) :
          G s n a₀ y = (ts.map fun t => Eval s t y).sum := hRep s y hy
      have he : G s n a₀ =ᶠ[𝓝 x] (fun y => (ts.map fun t => Eval s t y).sum) :=
        Filter.mem_of_superset (hU.mem_nhds hx) hp
      have hDiff (t : CovariantTerm q) (ht : t ∈ ts) :
          DifferentiableAt ℝ (Eval s t) x :=
        by
          have hB : DifferentiableAt ℝ t.coefficient x :=
            ((hAll t ht).2.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
          have hE : DifferentiableAt ℝ (E₀ s t) x :=
            local_slot_diff hU (hG s 0 t.slots) t.order t.derivativeSlots hx
          exact (hB.hasFDerivAt.clm_apply hE.hasFDerivAt).differentiableAt
      have hDE : fderiv ℝ (G s n a₀) x (e j) = (dts.map fun t => Eval s t x).sum := by
        calc
          _ = fderiv ℝ (fun y => (ts.map fun t => Eval s t y).sum) x (e j) :=
            congrArg (fun D : E →L[ℝ] Y => D (e j)) he.fderiv_eq
          _ = (ts.map fun t => fderiv ℝ (Eval s t) x (e j)).sum :=
            deriv_list ts (Eval s) x (e j) hDiff
          _ = (ts.map fun t => ((step j t).map fun r => Eval s r x).sum).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro t ht
            exact hStepEval s j t (hAll t ht).2 x hx
          _ = _ := (flatSum ts (step j) (fun t => Eval s t x)).symm
      have hCE : colour j x (G s n a₀ x) = (cts.map fun t => Eval s t x).sum := by
        rw [hp x hx]
        exact (hPost s (colour j) ts x).symm
      have hGE : (gts.map fun t => Eval s t x).sum =
          -(∑ k : Fin (q+n), ∑ t : Fin 3, gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
        calc
          _ = ∑ k : Fin (q+n), ∑ t : Fin 3, ((oneGam k t).map fun r => Eval s r x).sum := by
            simp only [gts,flatSum,List.map_ofFn,sumOfFn,Function.comp_apply] <;> rfl
          _ = ∑ k : Fin (q+n), ∑ t : Fin 3, -(gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro t ht
            have hlocal : G s n (Function.update a₀ k t) x =
                ((tup k t).map fun r => Eval s r x).sum :=
              hUpdRep k t s x hx
            simpa only [oneGam,negGam,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, ← hlocal] using hPost s (negGam j (a₀ k) t) (tup k t) x
          _ = _ := by simp only [Finset.sum_neg_distrib]
      change G s (n+1) a x = (((dts ++ cts) ++ gts).map fun t => Eval s t x).sum
      rw [← hcons,List.map_append,List.map_append,List.sum_append,List.sum_append,
        ← hDE,← hCE,hGE,dG s n a₀ j x hx]
      abel


end FiniteCoefficientAlgebra

open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients

section ActualBoundaryCoefficients
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)

private abbrev A := BoundaryActualAtlas.atlas S hS side
variable (i : (A S hS side).Chart)
private abbrev V₁ := (A S hS side).domain i
private abbrev C₁ := BoundaryActualConnection.connection S hS side
private abbrev colour₁ (j : Fin 3) (x : E) : EndY :=
  (C₁ S hS side).coefficient i x (basisVec j)
private abbrev gamma₁ (j k t : Fin 3) (x : E) : ℝ :=
  basisCoord t ((C₁ S hS side).christoffel i x (basisVec j) (basisVec k))
private theorem colour₁_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (colour₁ S hS side i j) (V₁ S hS side i) :=
  (BoundaryActualConnection.coefficient_smooth S hS side _).clm_apply contDiffOn_const
private theorem gamma₁_smooth (j k t : Fin 3) : ContDiffOn ℝ ∞ (gamma₁ S hS side i j k t) (V₁ S hS side i) :=
  (basisCoord t).contDiff.comp_contDiffOn
    (((BoundaryActualConnection.christoffel_smooth S hS side _).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)

private abbrev evalJet {q : ℕ} (F : (A S hS side).Chart → E → Tensor q)
    (k : ℕ) (a : Fin (q+k) → Fin 3) (x : E) : Y :=
  BoundaryOrderedJetFamilies.orderedJetOfFamily (C₁ S hS side) F k
    i x (fun j => basisVec (a j))

private theorem evalJet_smooth {q : ℕ} (F : (A S hS side).Chart → E → Tensor q)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) ((A S hS side).domain i))
    (k : ℕ) (a : Fin (q+k) → Fin 3) :
    ContDiffOn ℝ ∞ (evalJet S hS side i F k a) (V₁ S hS side i) :=
  orderedEvaluation_smooth _ _
    (BoundaryOrderedJetFamilies.orderedJetOfFamily_smooth (C₁ S hS side) F hF
      (BoundaryActualConnection.coefficient_smooth S hS side)
      (BoundaryActualConnection.christoffel_smooth S hS side) k i) _

private theorem evalJet_step {q : ℕ} (F : (A S hS side).Chart → E → Tensor q)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) ((A S hS side).domain i))
    (k : ℕ) (a : Fin (q+k) → Fin 3) (j : Fin 3) (x : E) (hx : x ∈ V₁ S hS side i) :
    fderiv ℝ (evalJet S hS side i F k a) x (basisVec j) =
      evalJet S hS side i F (k+1) (Fin.cons j a) x -
        colour₁ S hS side i j x (evalJet S hS side i F k a x) +
      ∑ l : Fin (q+k), ∑ t : Fin 3,
        gamma₁ S hS side i j (a l) t x • evalJet S hS side i F k (Function.update a l t) x := by
  classical
  let C := C₁ S hS side
  let T := BoundaryOrderedJetFamilies.orderedJetOfFamily C F k i
  let w : Fin (q+k) → E := fun l => basisVec (a l)
  let e := basisVec j
  let v : Fin ((q+k)+1) → E := Fin.cons e w
  have hs : ContDiffOn ℝ ∞ T (V₁ S hS side i) :=
    BoundaryOrderedJetFamilies.orderedJetOfFamily_smooth C F hF
      (BoundaryActualConnection.coefficient_smooth S hS side)
      (BoundaryActualConnection.christoffel_smooth S hS side) k i
  have hd : DifferentiableAt ℝ T x :=
    (hs.contDiffAt (((A S hS side).domain_open i).mem_nhds hx)).differentiableAt (by simp)
  have heq := orderedCovariantTensor_eq_readout C i T x hd v
  have hv : (fun l => basisVec ((Fin.cons j a : Fin ((q+k)+1) → Fin 3) l)) = v := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · simp [v,e]
    · simp [v,w]
  have hUp (l : Fin (q+k)) (t : Fin 3) :
      Function.update w l (basisVec t) = fun z => basisVec ((Function.update a l t) z) := by
    funext z
    by_cases h : z = l
    · subst z; simp
    · simp [Function.update_of_ne h,w]
  have hcor (l : Fin (q+k)) :
      T x (Function.update w l (C.christoffel i x e (w l))) =
        ∑ t : Fin 3, gamma₁ S hS side i j (a l) t x •
          evalJet S hS side i F k (Function.update a l t) x := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let Y := C.christoffel i x e (w l)
    let L := (T x).toContinuousLinearMap w l
    change L Y = _
    calc
      L Y = L (∑ t : Fin 3, (b.repr Y t) • b t) :=
        congrArg (fun y : E => L y) (b.sum_repr Y).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [map_smul]
        change (b.repr Y t) • T x (Function.update w l (basisVec t)) = _
        rw [hUp]
        rfl
  change fderiv ℝ (fun y => T y w) x e =
    orderedCovariantTensor C i T x (fun l => basisVec ((Fin.cons j a : Fin ((q+k)+1) → Fin 3) l)) -
      C.coefficient i x e (T x w) + _
  rw [hv,heq,covariantStepReadout]
  simp only [v,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ,hcor]
  abel

end ActualBoundaryCoefficients

private theorem colorRead_inj : Function.Injective boundaryColorRead := by
  intro a b h
  have hh (i : Fin 3) : FixedCone.colorCoordinate i (a-b) = 0 := by
    have he : FixedCone.colorCoordinate i a = FixedCone.colorCoordinate i b :=
      congrArg (fun z : NativeE 3 => z i) h
    rw [map_sub,he,sub_self]
  have hnorm : ‖a-b‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, FixedCone.color_inner]
    simp [hh]
  have hh' : ‖a-b‖ * ‖a-b‖ = 0 := by simpa only [pow_two] using hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh').elim id id))

private theorem colorRead_surj : Function.Surjective boundaryColorRead := by
  intro h
  let a : Y := WithLp.toLp 2 (h 0, (h 1 : ℂ) + (h 2 : ℂ) * Complex.I)
  refine ⟨a,?_⟩
  apply PiLp.ext
  intro i
  change FixedCone.colorCoordinate i a = h i
  fin_cases i <;> simp [FixedCone.colorCoordinate,a,Complex.mul_re,Complex.mul_im]

private def colorDecode : NativeE 3 →L[ℝ] Y :=
  (LinearEquiv.ofBijective boundaryColorRead.toLinearMap
    ⟨colorRead_inj,colorRead_surj⟩).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem colorDecode_read (a : Y) : colorDecode (boundaryColorRead a) = a :=
  (LinearEquiv.ofBijective boundaryColorRead.toLinearMap
    ⟨colorRead_inj,colorRead_surj⟩).symm_apply_apply a

section StageEstimate
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
variable (i : (A S hS side).Chart)
variable (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ (A S hS side).domain i)
variable (m : ℕ)

private abbrev Stage := boundaryCompactStage S hS side i Q
private abbrev Probe := boundaryCompactProbe S hS side i Q hQ hQU
private def boundaryStageSize (s : Stage S hS side i Q) : ℝ :=
  ∑ j : Fin 4, jetMax m (Probe S hS side i Q hQ hQU j s)

private theorem boundaryStageSize_nonneg (s : Stage S hS side i Q) :
    0 ≤ boundaryStageSize S hS side i Q hQ hQU m s :=
  Finset.sum_nonneg (fun _ _ => jetMax_nonneg hQ _ _)

set_option maxHeartbeats 650000 in
private theorem compactBoundary_slots {q : ℕ}
    (F : Stage S hS side i Q → (A S hS side).Chart → E → Tensor q)
    (hF : ∀ s j, ContDiffOn ℝ ∞ (F s j) ((A S hS side).domain j))
    (ind : (Fin q → Fin 3) → Fin 4)
    (hRead : ∀ s (a : Fin q → Fin 3) (x : E),
      boundaryColorRead (evalJet S hS side i (F s) 0 a x) =
        (Probe S hS side i Q hQ hQU (ind a) s).val x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : Stage S hS side i Q) (k : ℕ), k ≤ m →
      ∀ (a : Fin (q+k) → Fin 3) (x : E), x ∈ Q →
        ‖evalJet S hS side i (F s) k a x‖ ≤ D * boundaryStageSize S hS side i Q hQ hQU m s := by
  classical
  let G (s : Stage S hS side i Q) (k : ℕ) (a : Fin (q+k) → Fin 3) :=
    evalJet S hS side i (F s) k a
  let f (s : Stage S hS side i Q) (a : Fin q → Fin 3) := Probe S hS side i Q hQ hQU (ind a) s
  let size := boundaryStageSize S hS side i Q hQ hQU m
  have hSize (s : Stage S hS side i Q) : 0 ≤ size s :=
    boundaryStageSize_nonneg S hS side i Q hQ hQU m s
  have hOrd (s : Stage S hS side i Q) (a : Fin q → Fin 3)
      (k : ℕ) (hk : k ≤ m) (b : Fin k → Fin 3) (x : E) (hx : x ∈ Q) :
      ‖iteratedFDeriv ℝ k (G s 0 a) x (reverseBasisTuple 3 k b)‖ ≤ ‖colorDecode‖ * size s := by
    let g := (f s a).val
    have he : G s 0 a = colorDecode ∘ g := by
      funext y
      change G s 0 a y = colorDecode (g y)
      exact (colorDecode_read (G s 0 a y)).symm.trans (congrArg colorDecode (hRead s a y))
    have hSmooth : ContDiff ℝ ∞ g := (f s a).property.1
    let T := iteratedFDeriv ℝ k g x
    have hOp : ‖T (reverseBasisTuple 3 k b)‖ ≤ ‖T‖ := by
      simpa only [reverseBasisTuple, OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
        using T.le_opNorm (reverseBasisTuple 3 k b)
    have hJ : ‖T‖ ≤ jetMax m (f s a) := norm_iteratedFDeriv_le_jetMax hQ m (f s a) k hk x hx
    have hSg : jetMax m (f s a) ≤ size s :=
      Finset.single_le_sum (f := fun j => jetMax m (Probe S hS side i Q hQ hQU j s))
        (fun _ _ => jetMax_nonneg hQ _ _) (Finset.mem_univ (ind a))
    rw [he,colorDecode.iteratedFDeriv_comp_left (x := x) hSmooth.contDiffAt (by simp)]
    change ‖colorDecode (T (reverseBasisTuple 3 k b))‖ ≤ ‖colorDecode‖ * size s
    exact (colorDecode.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hOp.trans (hJ.trans hSg)) (norm_nonneg _))
  let I := Σ k : Fin (m+1), (Fin (q+k.val) → Fin 3)
  letI : Fintype I := inferInstanceAs (Fintype (Σ k : Fin (m+1), Fin (q+k.val) → Fin 3))
  have hEach (p : I) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ s (x : E), x ∈ Q → ‖G s p.1.val p.2 x‖ ≤ D * size s := by
    let ex := finite_covariant_expansion ((A S hS side).domain_open i) G
      (fun s k a => evalJet_smooth S hS side i (F s) (hF s) k a)
      (colour₁ S hS side i) (gamma₁ S hS side i)
      (colour₁_smooth S hS side i) (gamma₁_smooth S hS side i)
      (fun s k a j x hx => evalJet_step S hS side i (F s) (hF s) k a j x hx) p.1.val p.2
    let ts : List (CovariantTerm q) := Classical.choose ex
    let hts := (Classical.choose_spec ex).1
    let hRep := (Classical.choose_spec ex).2
    have hTerm (t : CovariantTerm q) : ∃ M : ℝ, 0 ≤ M ∧
        (t ∈ ts → ∀ x ∈ Q, ‖t.coefficient x‖ ≤ M) := by
      by_cases ht : t ∈ ts
      · obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (((hts t ht).2.continuousOn).mono hQU)
        exact ⟨max 0 M,le_max_left _ _,fun _ x hx => (hM x hx).trans (le_max_right _ _)⟩
      · exact ⟨0,le_rfl,fun h => (ht h).elim⟩
    choose M hM₀ hM using hTerm
    let B (t : CovariantTerm q) := M t * ‖colorDecode‖
    refine ⟨(ts.map B).sum,listNonneg ts B (fun t _ => mul_nonneg (hM₀ t) (norm_nonneg _)),?_⟩
    intro s x hx
    rw [hRep s x (hQU hx)]
    apply listBound
    intro t ht
    have hD := hOrd s t.slots t.order ((hts t ht).1.trans (Nat.le_of_lt_succ p.1.isLt))
      t.derivativeSlots x hx
    exact ((t.coefficient x).le_opNorm _).trans
      ((mul_le_mul (hM t ht x hx) hD (norm_nonneg _) (hM₀ t)).trans_eq
        (mul_assoc (M t) ‖colorDecode‖ (size s)).symm)
  choose D hD₀ hDAll using hEach
  refine ⟨∑ p : I, D p, Finset.sum_nonneg (fun p _ => hD₀ p),?_⟩
  intro s k hk a x hx
  let p : I := ⟨⟨k,Nat.lt_succ_of_le hk⟩,a⟩
  exact (hDAll p s x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _ => hD₀ b) (Finset.mem_univ p)) (hSize s))

private abbrev F0 (s : BoundaryActualCore.Core S hS side) :
    (A S hS side).Chart → E → Tensor 0 := (BoundaryActualPairOrderedCore.scalarCore S hS side s).val

private abbrev F1 (s : BoundaryActualCore.Core S hS side) :
    (A S hS side).Chart → E → Tensor 1 := (BoundaryActualPairOrderedCore.covectorCore S hS side s).val

set_option maxHeartbeats 650000 in
private theorem scalar_compactBoundary_slots :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : Stage S hS side i Q) (k : ℕ), k ≤ m →
      ∀ (a : Fin (0+k) → Fin 3) (x : E), x ∈ Q →
        ‖evalJet S hS side i (F0 S hS side s.val) k a x‖ ≤
          D * boundaryStageSize S hS side i Q hQ hQU m s :=
  compactBoundary_slots S hS side i Q hQ hQU m
    (fun s => F0 S hS side s.val)
    (fun s j => (BoundaryActualPairOrderedCore.scalarCore S hS side s.val).property.1 j)
    (fun _ => 0) (fun s a x => rfl)

set_option maxHeartbeats 650000 in
private theorem covector_compactBoundary_slots :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : Stage S hS side i Q) (k : ℕ), k ≤ m →
      ∀ (a : Fin (1+k) → Fin 3) (x : E), x ∈ Q →
        ‖evalJet S hS side i (F1 S hS side s.val) k a x‖ ≤
          D * boundaryStageSize S hS side i Q hQ hQU m s :=
  compactBoundary_slots S hS side i Q hQ hQU m
    (fun s => F1 S hS side s.val)
    (fun s j => (BoundaryActualPairOrderedCore.covectorCore S hS side s.val).property.1 j)
    (fun a => (a 0).succ) (fun s a x => rfl)

end StageEstimate


open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open BoundaryActualJetFamilies BoundaryActualJetEnergy

section NativePairingBounds
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
variable (i : (A S hS side).Chart)

private abbrev bg := BoundaryActualMetric.metric S hS side

private abbrev bGram (x : E) (a b : Fin 3) : ℝ :=
  (metricGram (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ((bg S hS side).tensor i x))⁻¹ a b

private theorem uniformInvGramOnCompact (Q : Set E) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A S hS side).domain i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Q, ∀ a b : Fin 3, |bGram S hS side i x a b| ≤ M := by
  classical
  have hOne (p : Fin 3 × Fin 3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Q,
      |bGram S hS side i x p.1 p.2| ≤ M := by
    let f : E → ℝ := fun x => bGram S hS side i x p.1 p.2
    have hf : ContDiffOn ℝ ∞ f ((A S hS side).domain i) :=
      Geometry.GG37.nativeInverseGramEntry_smooth (A S hS side) (bg S hS side) i p.1 p.2
    obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (hf.continuousOn.mono hQU)
    refine ⟨max 0 M,le_max_left _ _,fun x hx => ?_⟩
    have hu : ‖f x‖ ≤ max 0 M := (hM x hx).trans (le_max_right _ _)
    simpa only [Real.norm_eq_abs] using hu
  choose M hM₀ hM using hOne
  refine ⟨∑ p : Fin 3 × Fin 3, M p,Finset.sum_nonneg (fun p _ => hM₀ p),?_⟩
  intro x hx a b
  exact (hM (a,b) x hx).trans
    (Finset.single_le_sum (fun p _ => hM₀ p) (Finset.mem_univ (a,b)))

private theorem native_pairing_upper {r : ℕ} (x : E) (T : Tensor r) (M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ∀ a b : Fin 3, |bGram S hS side i x a b| ≤ M)
    (ht : ∀ a : Fin r → Fin 3, ‖T (fun j => basisVec (a j))‖ ≤ L) :
    nativeOrderedPairing (V := fun _ => Y) (bg S hS side) i x T T ≤
      (Fintype.card (Fin r → Fin 3) : ℝ)^2 * M^r * L^2 := by
  let I := Fin r → Fin 3
  let B : I → Y := fun a => T (fun j => basisVec (a j))
  let G : I → I → Fin r → ℝ := fun a b j => bGram S hS side i x (a j) (b j)
  let h := diagonal_algebra_bound (ι := I) (J := Fin r) (V := Y) M L hM hL G B
    (fun a b j => hg (a j) (b j)) ht
  change (∑ a : I, ∑ b : I, (∏ j : Fin r, G a b j) * inner ℝ (B a) (B b)) ≤ _
  simpa only [Fintype.card_fin] using h

private theorem native_pairing_zero {r : ℕ} (x : E) (T : Tensor r)
    (ht : ∀ a : Fin r → Fin 3, T (fun j => basisVec (a j)) = 0) :
    nativeOrderedPairing (V := fun _ => Y) (bg S hS side) i x T T = 0 := by
  classical
  let I := Fin r → Fin 3
  let B : I → Y := fun a => T (fun j => basisVec (a j))
  let G : I → I → Fin r → ℝ := fun a b j => bGram S hS side i x (a j) (b j)
  change (∑ a : I, ∑ b : I, (∏ j : Fin r, G a b j) * inner ℝ (B a) (B b)) = 0
  have hB : ∀ a : I, B a = 0 := ht
  simp only [hB,inner_zero_left,mul_zero,Finset.sum_const_zero]

private theorem evalJet_zero_on_open {q : ℕ}
    (F : (A S hS side).Chart → E → Tensor q)
    (hF : ∀ i', ContDiffOn ℝ ∞ (F i') ((A S hS side).domain i'))
    (U : Set E) (hU : IsOpen U) (hUD : U ⊆ (A S hS side).domain i)
    (hz : ∀ y ∈ U, ∀ a : Fin q → Fin 3, evalJet S hS side i F 0 a y = 0) :
    ∀ k (a : Fin (q+k) → Fin 3) (x : E), x ∈ U → evalJet S hS side i F k a x = 0 := by
  intro k
  induction k with
  | zero => intro a x hx; exact hz x hx a
  | succ k ih =>
    intro a x hx
    let j : Fin 3 := a 0
    let a₀ : Fin (q+k) → Fin 3 := Fin.tail a
    have hcons : (Fin.cons j a₀ : Fin ((q+k)+1) → Fin 3) = a := by
      funext l
      refine Fin.cases ?_ (fun k => ?_) l
      · simp only [Fin.cons_zero,j]
      · simp only [Fin.cons_succ,a₀,Fin.tail]
    have hEq : evalJet S hS side i F k a₀ =ᶠ[𝓝 x] (fun _ : E => (0 : Y)) :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => ih a₀ y hy)
    have hDiff : fderiv ℝ (evalJet S hS side i F k a₀) x (basisVec j) = 0 := by
      rw [hEq.fderiv_eq]
      simp
    have hn (b : Fin (q+k) → Fin 3) : evalJet S hS side i F k b x = 0 := ih b x hx
    have h := evalJet_step S hS side i F hF k a₀ j x (hUD hx)
    rw [hDiff,hcons] at h
    simpa only [hn,map_zero,sub_zero,smul_zero,Finset.sum_const_zero,add_zero] using h.symm

end NativePairingBounds

section StageMeasure
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
variable (i : (A S hS side).Chart)
variable (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ (A S hS side).domain i)
variable (circle0 : Circle) (m : ℕ)

include hQ hQU in
set_option maxHeartbeats 650000 in
private theorem stageOutside_pairEnergy_zero
    (s : Stage S hS side i Q) (j : (A S hS side).Chart) (x : E)
    (hx : x ∈ (A S hS side).domain j)
    (hp : (A S hS side).projection j x ∉ (A S hS side).projection i '' Q) (k : ℕ) :
    scalarJetEnergy S hS side s.val k j x = 0 ∧ covectorJetEnergy S hS side s.val k j x = 0 := by
  let B := A S hS side
  let P := B.projection i '' Q
  have hP : IsCompact P := hQ.image_of_continuousOn ((B.projection_continuous i).mono hQU)
  let U := B.domain j ∩ B.projection j ⁻¹' Pᶜ
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hd : B.domain j ∈ 𝓝 y := (B.domain_open j).mem_nhds hy.1
    have he : ContinuousAt (B.projection j) y := (B.projection_continuous j y hy.1).continuousAt hd
    have hh : Pᶜ ∈ 𝓝 (B.projection j y) := hP.isClosed.isOpen_compl.mem_nhds hy.2
    exact inter_mem hd (he hh)
  have hSupport : ∀ l y, y ∈ B.domain l → B.projection l y ∉ P → s.val.val l y = 0 :=
    (show (∀ y ∉ Q, s.val.val i y = 0) ∧
      (∀ l y, y ∈ B.domain l → B.projection l y ∉ P → s.val.val l y = 0) from s.property).2
  have hs (y : E) (hy : y ∈ U) : s.val.val j y = 0 := hSupport j y hy.1 hy.2
  have hxU : x ∈ U := ⟨hx,hp⟩
  have hr0 := evalJet_zero_on_open S hS side j (F0 S hS side s.val)
    (BoundaryActualPairOrderedCore.scalarCore S hS side s.val).property.1 U hU
    (fun _ hy => hy.1) (fun y hy a => by
      change (BoundaryActualPairOrderedCore.scalarCore S hS side s.val).val j y
        (fun z => basisVec (a z)) = 0
      rw [BoundaryActualPairOrderedCore.scalarCore_apply,hs y hy] <;> rfl) k
  have hr1 := evalJet_zero_on_open S hS side j (F1 S hS side s.val)
    (BoundaryActualPairOrderedCore.covectorCore S hS side s.val).property.1 U hU
    (fun _ hy => hy.1) (fun y hy a => by
      change (BoundaryActualPairOrderedCore.covectorCore S hS side s.val).val j y
        (fun z => basisVec (a z)) = 0
      rw [BoundaryActualPairOrderedCore.covectorCore_apply,hs y hy] <;> rfl) k
  exact ⟨native_pairing_zero S hS side j x (scalarJet S hS side s.val k j x)
      (fun a => hr0 a x hxU),
    native_pairing_zero S hS side j x (covectorJet S hS side s.val k j x)
      (fun a => hr1 a x hxU)⟩

set_option maxHeartbeats 650000 in
private theorem boundaryStage_controls_Hm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Stage S hS side i Q,
      ‖BoundaryActualSobolev.hmInsertion S hS side circle0 m s.val‖ ≤
        C * boundaryStageSize S hS side i Q hQ hQU m s := by
  classical
  let B := A S hS side
  let P := B.projection i '' Q
  let Kₑ := ASDGeometry.endKnot (K := K) side
  let μ := patchedConeMeasure Kₑ (n : ℝ)
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kₑ (Nat.cast_pos.mpr hS.metric.1)
  let exM := uniformInvGramOnCompact S hS side i Q hQ hQU
  let M := Classical.choose exM
  let hM := (Classical.choose_spec exM).1
  let hG := (Classical.choose_spec exM).2
  let ex0 := scalar_compactBoundary_slots S hS side i Q hQ hQU m
  let D0 := Classical.choose ex0
  let hD0 := (Classical.choose_spec ex0).1
  let hS0 := (Classical.choose_spec ex0).2
  let ex1 := covector_compactBoundary_slots S hS side i Q hQ hQU m
  let D1 := Classical.choose ex1
  let hD1 := (Classical.choose_spec ex1).1
  let hS1 := (Classical.choose_spec ex1).2
  let C0 (k : Fin (m+1)) := (Fintype.card (Fin (0+k.val) → Fin 3) : ℝ)^2 * M^(0+k.val) * D0^2
  let C1 (k : Fin (m+1)) := (Fintype.card (Fin (1+k.val) → Fin 3) : ℝ)^2 * M^(1+k.val) * D1^2
  let C : ℝ := ∑ k : Fin (m+1), (C0 k + C1 k)
  have hC : 0 ≤ C := by dsimp only [C,C0,C1]; positivity
  let mass := μ.real Set.univ
  have hmass : 0 ≤ mass := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt (C * mass),Real.sqrt_nonneg _,?_⟩
  intro s
  let p := boundaryStageSize S hS side i Q hQ hQU m s
  have hp := boundaryStageSize_nonneg S hS side i Q hQ hQU m s
  let f (q : Complement Kₑ) := ∑ k : Fin (m+1),
    (scalarEnergy S hS side circle0 s.val k.val q + covectorEnergy S hS side circle0 s.val k.val q)
  have hFInt : Integrable f μ := by
    let a (k : Fin (m+1)) : Complement Kₑ → ℝ :=
      scalarEnergy S hS side circle0 s.val k.val
    let b (k : Fin (m+1)) : Complement Kₑ → ℝ :=
      covectorEnergy S hS side circle0 s.val k.val
    have hi (k : Fin (m+1)) : Integrable (fun q => a k q + b k q) μ :=
      (BoundaryActualSobolev.scalarEnergy_integrable S hS side circle0 s.val k.val).add
        (BoundaryActualSobolev.covectorEnergy_integrable S hS side circle0 s.val k.val)
    change Integrable (fun q => ∑ k ∈ (Finset.univ : Finset (Fin (m+1))), (a k q + b k q)) μ
    exact integrable_finsetSum (Finset.univ : Finset (Fin (m+1))) (fun k _ => hi k)
  have hfx (q : Complement Kₑ) : f q ≤ C * p^2 := by
    by_cases hq : q.val ∈ P
    · obtain ⟨x,hx,hproj⟩ := hq
      have hu (k : Fin (m+1)) :
          scalarEnergy S hS side circle0 s.val k.val q +
            covectorEnergy S hS side circle0 s.val k.val q ≤ (C0 k + C1 k) * p^2 := by
        have he0 := BoundaryActualJetBounds.scalarEnergy_readback S hS side circle0 s.val
          k.val i x (hQU hx) q hproj
        have he1 := BoundaryActualJetBounds.covectorEnergy_readback S hS side circle0 s.val
          k.val i x (hQU hx) q hproj
        have hb0 := native_pairing_upper S hS side i x (scalarJet S hS side s.val k.val i x)
          M (D0 * p) hM (mul_nonneg hD0 hp) (hG x hx)
          (fun a => hS0 s k.val (Nat.le_of_lt_succ k.isLt) a x hx)
        have hb1 := native_pairing_upper S hS side i x (covectorJet S hS side s.val k.val i x)
          M (D1 * p) hM (mul_nonneg hD1 hp) (hG x hx)
          (fun a => hS1 s k.val (Nat.le_of_lt_succ k.isLt) a x hx)
        rw [← he0, ← he1]
        exact (add_le_add hb0 hb1).trans_eq (by dsimp only [C0,C1]; ring)
      calc
        f q ≤ ∑ k : Fin (m+1), (C0 k + C1 k) * p^2 :=
          Finset.sum_le_sum (fun k _ => hu k)
        _ = C * p^2 := (Finset.sum_mul ..).symm
    · obtain ⟨j,x,hx,hproj⟩ := B.covers q.val
      have hx' : B.projection j x ∉ P := hproj ▸ hq
      have hz (k : Fin (m+1)) :
          scalarEnergy S hS side circle0 s.val k.val q +
            covectorEnergy S hS side circle0 s.val k.val q = 0 := by
        have he0 := BoundaryActualJetBounds.scalarEnergy_readback S hS side circle0 s.val
          k.val j x hx q hproj
        have he1 := BoundaryActualJetBounds.covectorEnergy_readback S hS side circle0 s.val
          k.val j x hx q hproj
        have h := stageOutside_pairEnergy_zero S hS side i Q hQ hQU s j x hx hx' k.val
        rw [← he0,← he1,h.1,h.2,add_zero]
      have hf : f q = 0 := by simp only [f,hz,Finset.sum_const_zero]
      rw [hf]
      positivity
  have hNorm := BoundaryActualSobolev.hmInsertion_norm_sq_integral S hS side circle0 s.val m
  have hInt : (∫ q, f q ∂μ) ≤ ∫ _ : Complement Kₑ, C * p^2 ∂μ :=
    integral_mono hFInt (integrable_const _) hfx
  have hConst : (∫ _ : Complement Kₑ, C * p^2 ∂μ) = mass * (C*p^2) := by
    rw [integral_const]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hp)).mp
  calc
    _ = ∫ q, f q ∂μ := hNorm
    _ ≤ _ := hInt
    _ = _ := by rw [hConst,mul_pow,Real.sq_sqrt (mul_nonneg hC hmass)]; ring

set_option maxHeartbeats 650000 in
private theorem boundaryStage_insertion_continuous :
    letI := boundaryCompactStageTopology S hS side i Q hQ hQU
    Continuous (fun s : Stage S hS side i Q =>
      BoundaryActualSobolev.hmInsertion S hS side circle0 m s.val) := by
  let ex := boundaryStage_controls_Hm S hS side i Q hQ hQU circle0 m
  let C : ℝ := Classical.choose ex
  let hC := (Classical.choose_spec ex).1
  let h := (Classical.choose_spec ex).2
  exact boundaryStage_continuous_from_bound S hS side i Q hQ hQU circle0 m C hC h

end StageMeasure


set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency true in
theorem originalBoundaryCompleted_negativeDual
    {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (m : ℕ) :
    let E := BoundaryActualCore.Core S hS side
    let Hm := BoundaryActualSobolev.Hm S hS side circle0 m
    let J : E →ₗ[ℝ] Hm := BoundaryActualSobolev.hmInsertion S hS side circle0 m
    let ρ (F : Hm →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ := F.toLinearMap.comp J
    Function.Injective ρ ∧
      (∀ (F : Hm →L[ℝ] ℝ) (t : E), ρ F t = F (J t)) ∧
      (∀ (F : Hm →L[ℝ] ℝ) (i : (BoundaryActualAtlas.atlas S hS side).Chart)
        (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
        (hQU : Q ⊆ (BoundaryActualAtlas.atlas S hS side).domain i),
          letI := boundaryCompactStageTopology S hS side i Q hQ hQU
          Continuous (fun t : boundaryCompactStage S hS side i Q => ρ F t.val)) ∧
      (∀ (F : Hm →L[ℝ] ℝ) (C : ℝ), 0 ≤ C →
        (‖F‖ ≤ C ↔ ∀ t : E, ‖ρ F t‖ ≤ C * ‖J t‖)) ∧
      (∀ F : Hm →L[ℝ] ℝ,
        ‖F‖ = sSup {r : ℝ | ∃ t : E, ‖J t‖ ≤ 1 ∧ r = ‖ρ F t‖}) ∧
      (∀ T : E →ₗ[ℝ] ℝ, (∃ C : ℝ, 0 ≤ C ∧ ∀ t : E, ‖T t‖ ≤ C * ‖J t‖) →
        ∃! F : Hm →L[ℝ] ℝ, ρ F = T) := by
  let G := BoundaryActualSobolev.hmPreInner S hS side circle0 m
  let E := BoundaryActualCore.Core S hS side
  let Hm := BoundaryActualSobolev.Hm S hS side circle0 m
  let J : E →ₗ[ℝ] Hm := BoundaryActualSobolev.hmInsertion S hS side circle0 m
  let rho (F : Hm →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ := F.toLinearMap.comp J
  let P (F : Hm →L[ℝ] ℝ) : Prop :=
    ∀ (i : (BoundaryActualAtlas.atlas S hS side).Chart)
      (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
      (hQU : Q ⊆ (BoundaryActualAtlas.atlas S hS side).domain i),
        letI := boundaryCompactStageTopology S hS side i Q hQ hQU
        Continuous (fun t : boundaryCompactStage S hS side i Q => rho F t.val)
  have hP (F : Hm →L[ℝ] ℝ) : P F := by
    intro i Q hQ hQU
    let Z := boundaryCompactStage S hS side i Q
    letI : TopologicalSpace Z := boundaryCompactStageTopology S hS side i Q hQ hQU
    let z : Z → Hm := fun t => J t.val
    have hz : Continuous z := boundaryStage_insertion_continuous S hS side i Q hQ hQU circle0 m
    change Continuous (F ∘ z)
    exact F.continuous.comp hz
  exact complete_negative_dual G P hP

set_option pp.universes true
set_option pp.fullNames true
#check boundaryCompactStage
#print axioms boundaryCompactStage
#check boundaryCompactProbe
#print axioms boundaryCompactProbe
#check boundaryCompactStageTopology
#print axioms boundaryCompactStageTopology
#check originalBoundaryCompleted_negativeDual
#print axioms originalBoundaryCompleted_negativeDual

end KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual
