import KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime

/-!
The SAME actual first jet, evaluated on the actual product fields. The
spatial product fields are parallel in the outward-time direction because
the same original LC formula is torsion-free, T is parallel, and their
actual mixed brackets vanish. Hence the two mixed first-jet entries are
the actual connection derivatives of the same scalar/one-form components.

This is a pointwise smooth-core calculation. No full-cover smoothness,
L2 graph identification, temporal-gauge assumption, or spectral assertion
is introduced. The boundary readout and all four completed operator rows
remain separate statements. SOURCE-ONLY until native source and audit pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeMetricCoordinates
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeEndParameterGeometry PositiveWeightSupply
open ActualProductEndTimeField ActualProductEndParallelTime

section GenericFirstJet
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The pointwise reconstruction agrees with the actual tensorial first
derivative of the same smooth tensor. This uses no old-vector Lp assertion. -/
theorem actualFirstJetTensor_eq_nativeCovariantTensor
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a) :
    actualFirstJetTensor F g A b a = nativeCovariantTensor F g A a ha := by
  funext q
  apply tensor_eq_of_metricFrame_eq g q
  intro index
  rw [actualFirstJetTensor_frame,nativeCovariantTensor_eq_jetAt_one]
  rfl

/-- Evaluation on genuinely differentiable actual fields, retaining the
original LC correction for the same old covariant slot. -/
theorem actualFirstJetTensor_on_fields
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X Y : VectorField (n := n) (M := M)) (q : M)
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 n) M)) q) :
    actualFirstJetTensor F g A b a q ![X q,Y q] =
      A (fun x => a x (fun _ => Y x)) q (X q) -
        a q (fun _ => leviCivitaFormula g Y X q) := by
  let Z : Fin 2 → VectorField (n := n) (M := M) := ![X,Y]
  have hZ (i : Fin 2) : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x,Z i x⟩ : TangentBundle (𝓡 n) M)) q := by
    fin_cases i
    · exact hX
    · exact hY
  have hv : (fun i => Z i q) = ![X q,Y q] := by
    funext i
    fin_cases i <;> rfl
  have h := nativeCovariantTensor_on_differentiable_fields F g A a ha Z q hZ
  rw [actualFirstJetTensor_eq_nativeCovariantTensor F g A b a ha]
  rw [hv] at h
  simpa [covariantStep,Z,Fin.sum_univ_one,Fin.eq_zero] using h

end GenericFirstJet

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen G side)
  (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- Torsion-free and the actual mixed bracket yield the other parallel
identity: every same product-frame member is parallel along T. -/
theorem actualParallelEndFrame_along_time
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    leviCivitaFormula D.metric
      (actualParallelEndFrame G nu z₀ side anchor i)
      (actualParallelEndFrame G nu z₀ side anchor 0)
      (nativeProductEndPoint G side p) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := nativeLeviCivita_torsion D.metric
    (actualParallelEndFrame G nu z₀ side anchor i)
    (actualParallelEndFrame G nu z₀ side anchor 0)
    (nativeProductEndPoint G side p)
  rw [actualParallelEndFrame_time_derivative_zero G nu z₀ side anchor D hD p ht i,
    actualParallelEndFrame_time_bracket G nu z₀ side anchor D hD p i] at h
  exact neg_eq_zero.mp (by simpa only [zero_sub] using h)

variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

include hD in
/-- The mixed (time, i) first-jet entry is the connection derivative of
the SAME component a(E_i); no product of unrelated witnesses is used. -/
theorem actualFirstJetTensor_time_frame
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let q := nativeProductEndPoint G side p
    let e := actualParallelEndFrame G nu z₀ side anchor
    actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a
      q ![e 0 q,e i q] = Dref.val (fun x => a x (fun _ => e i x)) q (e 0 q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := nativeProductEndPoint G side p
  let e := actualParallelEndFrame G nu z₀ side anchor
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hs (j : Fin 4) :=
    (actualParallelEndFrame_contMDiffAt G nu z₀ side anchor D hD j q hq).mdifferentiableAt
      (by simp)
  have h := actualFirstJetTensor_on_fields AdjointModel D.metric Dref.val
    ASDDomains.coefficientBasis a ha (e 0) (e i) q (hs 0) (hs i)
  have hc := actualParallelEndFrame_along_time G nu z₀ side anchor D hD p ht i
  have hz : a (nativeProductEndPoint G side p) (fun _ => 0) = 0 :=
    (a (nativeProductEndPoint G side p)).map_coord_zero 0 rfl
  simpa only [q,e,hc,hz,sub_zero] using h

include hD in
/-- The mixed (i, time) entry is the connection derivative of the SAME
scalar component a(T), because the actual T is parallel in direction i. -/
theorem actualFirstJetTensor_frame_time
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let q := nativeProductEndPoint G side p
    let e := actualParallelEndFrame G nu z₀ side anchor
    actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a
      q ![e i q,e 0 q] = Dref.val (fun x => a x (fun _ => e 0 x)) q (e i q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := nativeProductEndPoint G side p
  let e := actualParallelEndFrame G nu z₀ side anchor
  have hq : q.val ∈ actualEndOpen G side := ⟨(p.1.val,p.2),rfl⟩
  have hs (j : Fin 4) :=
    (actualParallelEndFrame_contMDiffAt G nu z₀ side anchor D hD j q hq).mdifferentiableAt
      (by simp)
  have h := actualFirstJetTensor_on_fields AdjointModel D.metric Dref.val
    ASDDomains.coefficientBasis a ha (e i) (e 0) q (hs i) (hs 0)
  have hc := actualParallelEndFrame_time_derivative_zero G nu z₀ side anchor D hD p ht i
  have hz : a (nativeProductEndPoint G side p) (fun _ => 0) = 0 :=
    (a (nativeProductEndPoint G side p)).map_coord_zero 0 rfl
  simpa only [q,e,hc,hz,sub_zero] using h

include hD in
/-- The actual mixed exterior row, before applying the original end
Hilbert readout. Both terms use one a, its same first tensor, and Dref. -/
theorem actualFirstJetTensor_mixed_row
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let q := nativeProductEndPoint G side p
    let e := actualParallelEndFrame G nu z₀ side anchor
    let da := actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a
    da q ![e 0 q,e i q] - da q ![e i q,e 0 q] =
      Dref.val (fun x => a x (fun _ => e i x)) q (e 0 q) -
        Dref.val (fun x => a x (fun _ => e 0 x)) q (e i q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  rw [actualFirstJetTensor_time_frame G nu z₀ side anchor D hD E J Aref Dref a ha p ht i,
    actualFirstJetTensor_frame_time G nu z₀ side anchor D hD E J Aref Dref a ha p ht i]

#print axioms actualFirstJetTensor_eq_nativeCovariantTensor
#print axioms actualFirstJetTensor_on_fields
#print axioms actualParallelEndFrame_along_time
#print axioms actualFirstJetTensor_time_frame
#print axioms actualFirstJetTensor_frame_time
#print axioms actualFirstJetTensor_mixed_row
end KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
