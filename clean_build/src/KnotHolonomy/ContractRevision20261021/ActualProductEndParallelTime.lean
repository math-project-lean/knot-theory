import KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField

/-!
The SAME physical outward-time field is parallel for the ORIGINAL LC formula
on the actual t>1 product end. The proof uses the actual smooth patched cone
frame, constant metric pairings, actual mixed brackets, and the original Koszul
identity. Full-cover time extension, boundary connection normal form, weights,
closed graphs, and a spectral gap are not input hypotheses.
Proof/API restoration: namespace, retained frame parameter, and explicit reductions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeEndParameterGeometry NativeCovariantCalculus
open PositiveWeightSupply ActualProductEndTimeField NativeEndTranslation

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen G side)

/-- A physical field, not a pointwise choice of unrelated frames. Its spatial
members are the lifts of the original global patched-cone fields. -/
def actualParallelEndFrame (i : Fin 4) (q : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) q :=
  Fin.cases (actualOutwardTimeField G side anchor q)
    (fun j => nativeProductEndPushforward G side anchor
      (fun p => (patchedConeFrame (ASDGeometry.endKnot (K := K) side)
        (nu : ℝ) z₀ p.1 j,0)) q) i

theorem actualParallelEndFrame_atPoint
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualParallelEndFrame G nu z₀ side anchor i (nativeProductEndPoint G side p) =
      actualProductEndFrame G nu z₀ side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  refine Fin.cases ?_ (fun j => ?_) i
  · exact actualOutwardTimeField_atPoint G side anchor p
  · simp only [actualParallelEndFrame,Fin.cases_succ]
    rw [nativeProductEndPushforward_atPoint,nativeProductEndPoint_mfderiv]
    rfl

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
theorem actualParallelEndFrame_contMDiffAt (i : Fin 4)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,actualParallelEndFrame G nu z₀ side anchor i y⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast hD.1.ne'
  refine Fin.cases ?_ (fun j => ?_) i
  · exact actualOutwardTimeField_contMDiffAt G side anchor q hq
  · exact nativeProductEndPushforward_contMDiffAt G side anchor _
      (nativeProductEndLeftLift_contMDiff side _
        (patchedConeFrame_contMDiff _ hnu z₀ j)) q hq

include hD in
theorem actualParallelEndFrame_metric_germ
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i j : Fin 4) :
    (fun q => D.metric.tensor q (actualParallelEndFrame G nu z₀ side anchor i q)
      (actualParallelEndFrame G nu z₀ side anchor j q)) =ᶠ[𝓝 (nativeProductEndPoint G side p)]
        (fun _ => if i = j then (1 : ℝ) else 0) := by
  let q := nativeProductEndPoint G side p
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hrange : ∀ᶠ r : ASDGeometry.Complement G in 𝓝 q,
      r.val ∈ actualEndOpen G side := (physicalEndOpen G side).isOpen.mem_nhds hq
  have htq : 1 < actualComplementTime G q := by
    have hh : actualComplementTime G (nativeProductEndPoint G side p) = p.2.val :=
      actualComplementTime_endPoint G side (p.1.val,p.2) _
    exact hh.symm ▸ ht
  have htime : ∀ᶠ r in 𝓝 q, 1 < actualComplementTime G r :=
    (actualComplementTime_continuous G).continuousAt.eventually (isOpen_Ioi.mem_nhds htq)
  filter_upwards [hrange,htime] with r hr hrt
  let pr := nativeProductEndParameter G side anchor r
  have hpoint : nativeProductEndPoint G side pr = r :=
    nativeProductEndPoint_parameter G side anchor r hr
  have htr : 1 < pr.2.val := by
    have hh : actualComplementTime G (nativeProductEndPoint G side pr) = pr.2.val :=
      actualComplementTime_endPoint G side (pr.1.val,pr.2) _
    rw [hpoint] at hh
    rwa [hh] at hrt
  rw [← hpoint,actualParallelEndFrame_atPoint,actualParallelEndFrame_atPoint]
  exact actualProductEndFrame_metric G nu z₀ side (pr.1.val,pr.2) _ D hD htr i j

include hD in
theorem actualParallelEndFrame_time_bracket
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    _root_.VectorField.mlieBracket (𝓡 4)
      (actualParallelEndFrame G nu z₀ side anchor i)
      (actualParallelEndFrame G nu z₀ side anchor 0) (nativeProductEndPoint G side p) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast hD.1.ne'
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [_root_.VectorField.mlieBracket_self,Pi.zero_apply]
  · exact actualSpatial_time_bracket_zero G side anchor _
      (patchedConeFrame_contMDiff _ hnu z₀ j) p

include hD in
/-- All brackets of the actual product frame are spatial. This includes the
mixed bracket identities and uses no special form of the boundary connection. -/
theorem actualParallelEndFrame_bracket_time_pair
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i j : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (_root_.VectorField.mlieBracket (𝓡 4)
        (actualParallelEndFrame G nu z₀ side anchor i)
        (actualParallelEndFrame G nu z₀ side anchor j) (nativeProductEndPoint G side p))
      (actualParallelEndFrame G nu z₀ side anchor 0 (nativeProductEndPoint G side p)) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast hD.1.ne'
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [_root_.VectorField.mlieBracket_swap_apply,
      actualParallelEndFrame_time_bracket G nu z₀ side anchor D hD p j]
    simp
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [actualParallelEndFrame_time_bracket G nu z₀ side anchor D hD p i.succ]
      simp
    · have he (k : Fin 3) : actualParallelEndFrame G nu z₀ side anchor k.succ =
          nativeProductEndPushforward G side anchor (fun r =>
            (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ r.1 k,0)) := by
        funext r
        rfl
      rw [he i,he j]
      simp only [actualParallelEndFrame,Fin.cases_zero]
      rw [nativeProductEndLeftPushforward_mlieBracket G side anchor _ _
        (patchedConeFrame_contMDiff _ hnu z₀ i)
        (patchedConeFrame_contMDiff _ hnu z₀ j) p]
      rw [D.metric.symmetric]
      exact actualOutwardTime_metric_pair G D hD side anchor p ht _

include hD in
/-- The actual original LC expression has zero pairing with every member of
the same actual frame when differentiating T in any frame direction. -/
theorem actualParallelEndFrame_time_derivative_pair_zero
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i j : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (leviCivitaFormula D.metric (actualParallelEndFrame G nu z₀ side anchor 0)
        (actualParallelEndFrame G nu z₀ side anchor i) (nativeProductEndPoint G side p))
      (actualParallelEndFrame G nu z₀ side anchor j (nativeProductEndPoint G side p)) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let E := actualParallelEndFrame G nu z₀ side anchor
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hs (k : Fin 4) := actualParallelEndFrame_contMDiffAt G nu z₀ side anchor D hD k q hq
  have hd (a b : Fin 4) (v : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) (fun r => D.metric.tensor r (E a r) (E b r)) q v = 0 := by
    have he := actualParallelEndFrame_metric_germ G nu z₀ side anchor D hD p ht a b
    unfold mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  have hi0 := actualParallelEndFrame_time_bracket G nu z₀ side anchor D hD p i
  have h0j : _root_.VectorField.mlieBracket (𝓡 4) (E 0) (E j) q = 0 := by
    rw [_root_.VectorField.mlieBracket_swap_apply,
      actualParallelEndFrame_time_bracket G nu z₀ side anchor D hD p j,neg_zero]
  have hji := actualParallelEndFrame_bracket_time_pair G nu z₀ side anchor D hD p ht j i
  have hk := nativeLeviCivita_koszul D.metric q (E i) (E 0) (E j) (hs i) (hs 0) (hs j)
  unfold nativeKoszulScalar at hk
  rw [hd,hd,hd,hi0,h0j,hji] at hk
  simp only [map_zero,ContinuousLinearMap.zero_apply,zero_add,add_zero,sub_zero] at hk
  linarith

include hD in
theorem actualParallelEndFrame_time_derivative_zero
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    leviCivitaFormula D.metric (actualParallelEndFrame G nu z₀ side anchor 0)
      (actualParallelEndFrame G nu z₀ side anchor i) (nativeProductEndPoint G side p) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := nativeProductEndPoint G side p
  let E := actualParallelEndFrame G nu z₀ side anchor
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let b := actualProductEndTangentBasis G nu z₀ side (p.1.val,p.2) hp D hD ht
  let w := leviCivitaFormula D.metric (E 0) (E i) q
  have he (j : Fin 4) : E j q = b j := by
    exact (actualParallelEndFrame_atPoint G nu z₀ side anchor p j).trans
      (actualProductEndTangentBasis_apply G nu z₀ side (p.1.val,p.2) hp D hD ht j).symm
  have hwj (j : Fin 4) : D.metric.tensor q w (b j) = 0 := by
    rw [← he j]
    exact actualParallelEndFrame_time_derivative_pair_zero G nu z₀ side anchor D hD p ht i j
  have hww : D.metric.tensor q w w = 0 := by
    calc
      _ = D.metric.tensor q w (∑ j : Fin 4, b.repr w j • b j) := by rw [b.sum_repr]
      _ = 0 := by simp only [map_sum,map_smul,hwj,smul_zero,Finset.sum_const_zero]
  by_contra hw
  have hpos := D.metric.positive q w hw
  linarith

/-- The direction argument of the original formula depends only on the
actual tangent value; no smoothness of the direction field is imposed. -/
theorem actualLC_direction_point_congr {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric (n := n) M) (T X Y : VectorField (n := n) (M := M))
    (q : M) (h : X q = Y q) :
    leviCivitaFormula g T X q = leviCivitaFormula g T Y q := by
  have he : chartVector q X ((extChartAt (𝓡 n) q) q) =
      chartVector q Y ((extChartAt (𝓡 n) q) q) := by
    rw [chartVector_at_center,chartVector_at_center,h]
  simp only [leviCivitaFormula,he]

include hD z₀ in
/-- Parallelness on every SAME physical tangent direction, obtained from
the genuine spanning frame and the original direction-linear formula. -/
theorem actualOutwardTime_parallel
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (X : VectorField (n := 4) (M := ASDGeometry.Complement G)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    leviCivitaFormula D.metric (actualOutwardTimeField G side anchor) X
      (nativeProductEndPoint G side p) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  classical
  let q := nativeProductEndPoint G side p
  let E := actualParallelEndFrame G nu z₀ side anchor
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let b := actualProductEndTangentBasis G nu z₀ side (p.1.val,p.2) hp D hD ht
  let Z : VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    ∑ i : Fin 4, (fun _ : ASDGeometry.Complement G => b.repr (X q) i) • E i
  have hZq : Z q = X q := by
    change (∑ i : Fin 4, b.repr (X q) i • E i q) = X q
    have he (i : Fin 4) : E i q = b i := by
      exact (actualParallelEndFrame_atPoint G nu z₀ side anchor p i).trans
        (actualProductEndTangentBasis_apply G nu z₀ side (p.1.val,p.2) hp D hD ht i).symm
    simp_rw [he]
    exact b.sum_repr (X q)
  have hsum (s : Finset (Fin 4)) :
      leviCivitaFormula D.metric (E 0)
        (∑ i ∈ s, (fun _ : ASDGeometry.Complement G => b.repr (X q) i) • E i) q = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,zero_smul,Pi.zero_apply] using
        (nativeLeviCivita_direction_smul D.metric (E 0) (E 0)
          (0 : ASDGeometry.Complement G → ℝ) q)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,nativeLeviCivita_direction_add,
        nativeLeviCivita_direction_smul,
        actualParallelEndFrame_time_derivative_zero G nu z₀ side anchor D hD p ht i,
        smul_zero,ih,add_zero]
  have hc := actualLC_direction_point_congr D.metric (E 0) X Z q hZq.symm
  exact hc.trans (hsum Finset.univ)

#print axioms actualParallelEndFrame_metric_germ
#print axioms actualParallelEndFrame_time_derivative_zero
#print axioms actualOutwardTime_parallel

end KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
