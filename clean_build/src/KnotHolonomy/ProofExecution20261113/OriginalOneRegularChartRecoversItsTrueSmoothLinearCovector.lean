import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 48000000

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartRecoversItsTrueSmoothLinearCovector

universe u

/- Only the fixed Euclidean projections enter this synthesis.  In
   particular, differentiating this expression never differentiates a
   measurable choice of orthonormal frames. -/
private def synthesize (a : Fin 4 → ℝ) : Model 4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, a i • (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)

private theorem synthesize_apply (a : Fin 4 → ℝ) (x : Model 4) :
    synthesize a x = ∑ i : Fin 4, a i * x i := by
  unfold synthesize
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change a i • (x i : ℝ) = a i * x i
  exact smul_eq_mul _ _

private theorem synthesize_basis (a : Fin 4 → ℝ) (j : Fin 4) :
    synthesize a (EuclideanSpace.basisFun (Fin 4) ℝ j) = a j := by
  rw [synthesize_apply, EuclideanSpace.basisFun_apply]
  change (∑ i : Fin 4, a i * (PiLp.single 2 j (1 : ℝ) : Model 4) i) = a j
  simp [PiLp.single_apply]

private theorem synthesize_smooth
    (U : Set (Model 4)) (H : Model 4 → Fin 4 → ℝ)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U) :
    ContDiffOn ℝ ∞ (fun w => synthesize (H w)) U := by
  let term : Fin 4 → Model 4 → Model 4 →L[ℝ] ℝ :=
    fun i w => H w i • (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ContDiffOn ℝ ∞ (term i) U := by
    intro i _
    exact (hH i).smul contDiffOn_const
  exact ContDiffOn.sum (f := term) hs

/- Reading a covector on the standard basis loses no information.
   Keep the scalar order of the projection formula so that the same
   formula can later be read on the moving columns. -/
private theorem expand_covector
    (L : Model 4 →L[ℝ] ℝ) (x : Model 4) :
    L x = ∑ i : Fin 4, L (EuclideanSpace.basisFun (Fin 4) ℝ i) * x i := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hx : ∑ i : Fin 4, x i • b i = x := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc
    L x = L (∑ i : Fin 4, x i • b i) := congrArg L hx.symm
    _ = ∑ i : Fin 4, L (b i) * x i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]

private theorem covector_of_basis_values
    (L : Model 4 →L[ℝ] ℝ) (a : Fin 4 → ℝ)
    (ha : ∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = a i) :
    synthesize a = L := by
  apply ContinuousLinearMap.ext
  intro x
  rw [synthesize_apply, expand_covector L x]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t * x i) (ha i).symm

/- The readout acts between two copies of the same four-dimensional
   coefficient space.  This avoids any identification of a chart's
   tangent space with a dual carrying a different metric. -/
private def columnReadout (D : Fin 4 → Model 4) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := fun a j => ∑ i : Fin 4, a i * (D j) i
  map_add' := by
    intro a b
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem columnReadout_covector
    (D : Fin 4 → Model 4) (L : Model 4 →L[ℝ] ℝ) (j : Fin 4) :
    columnReadout D (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) j =
      L (D j) :=
  (expand_covector L (D j)).symm

private theorem columnReadout_surjective
    (D : Fin 4 → Model 4)
    (hfull : ∀ v : Model 4, ∃ L : Model 4 →L[ℝ] ℝ, ∀ j, L (D j) = v j) :
    Surjective (columnReadout D) := by
  intro a
  let v : Model 4 := WithLp.toLp 2 a
  obtain ⟨L, hL⟩ := hfull v
  refine ⟨fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i), ?_⟩
  funext j
  exact (columnReadout_covector D L j).trans (hL j)

private theorem covector_of_column_values
    (D : Fin 4 → Model 4)
    (hfull : ∀ v : Model 4, ∃ L : Model 4 →L[ℝ] ℝ, ∀ j, L (D j) = v j)
    (L R : Model 4 →L[ℝ] ℝ)
    (heq : ∀ j, L (D j) = R (D j)) :
    L = R := by
  have hinj : Injective (columnReadout D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := columnReadout D) rfl).mpr (columnReadout_surjective D hfull)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : (fun i => L (b i)) = (fun i => R (b i)) := by
    apply hinj
    funext j
    exact (columnReadout_covector D L j).trans
      ((heq j).trans (columnReadout_covector D R j).symm)
  have hl := covector_of_basis_values L (fun i => L (b i)) (fun _ => rfl)
  have hr := covector_of_basis_values R (fun i => R (b i)) (fun _ => rfl)
  exact hl.symm.trans ((congrArg synthesize hb).trans hr)

/- A local realization simultaneously describes the two sets of
   readings.  Only at points where the chart coefficients agree do we
   identify the smooth synthesis with this particular realization. -/
private theorem realize_at_agreement
    (D : Fin 4 → Model 4) (v : Model 4) (a A : Fin 4 → ℝ)
    (hreal : ∃ L : Model 4 →L[ℝ] ℝ,
      (∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = A i) ∧
      (∀ i, L (D i) = v i))
    (ha : a = A) :
    ∀ i, synthesize a (D i) = v i := by
  obtain ⟨L, hbase, hframe⟩ := hreal
  have hl : synthesize a = L :=
    covector_of_basis_values L a fun i => (hbase i).trans (congrFun ha i).symm
  rw [hl]
  exact hframe

private theorem realize_ae
    (U : Set (Model 4)) (hU : MeasurableSet U)
    (F : Model 4 → Fin 4 → Model 4) (v : Model 4 → Model 4)
    (H Y : Model 4 → Fin 4 → ℝ)
    (hreal : ∀ w ∈ U, ∃ L : Model 4 →L[ℝ] ℝ,
      (∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = Y w i) ∧
      (∀ i, L (F w i) = v w i))
    (hHY : H =ᵐ[volume.restrict U] Y) :
    ∀ᵐ w ∂volume.restrict U, ∀ i, synthesize (H w) (F w i) = v w i := by
  filter_upwards [ae_restrict_mem hU, hHY] with w hw h
  exact realize_at_agreement (F w) (v w) (H w) (Y w) (hreal w hw) h

/- Restrict the simultaneous frame equalities before passing to equality
   of the continuous fields. No continuity of the frame is involved. -/
private theorem unique_on_subdomain
    (W U : Set (Model 4)) (hU : IsOpen U) (hsub : U ⊆ W)
    (F : Model 4 → Fin 4 → Model 4) (v : Model 4 → Model 4)
    (hfull : ∀ w ∈ W, ∀ a : Model 4, ∃ L : Model 4 →L[ℝ] ℝ,
      ∀ i, L (F w i) = a i)
    (T R : Model 4 → Model 4 →L[ℝ] ℝ)
    (hT : ContinuousOn T W) (hR : ContinuousOn R U)
    (ht : ∀ᵐ w ∂volume.restrict W, ∀ i, T w (F w i) = v w i)
    (hr : ∀ᵐ w ∂volume.restrict U, ∀ i, R w (F w i) = v w i) :
    EqOn T R U := by
  have htU : ∀ᵐ w ∂volume.restrict U, ∀ i, T w (F w i) = v w i :=
    ae_restrict_of_ae_restrict_of_subset hsub ht
  have heq : T =ᵐ[volume.restrict U] R := by
    filter_upwards [ae_restrict_mem hU.measurableSet, htU, hr] with w hw h₁ h₂
    apply covector_of_column_values (F w) (hfull w (hsub hw)) (T w) (R w)
    intro i
    exact (h₁ i).trans (h₂ i).symm
  exact Measure.eqOn_open_of_ae_eq heq hU (hT.mono hsub) hR

theorem one_regular_chart_recovers_its_true_smooth_linear_covector :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ y : P → Model 4,
      let Y := fun (w : Model 4) (i : Fin 4) =>
        ∑ k : Fin 4, (mat (F w))⁻¹ k i * y (c.symm w) k;
      ∀ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) c.target) →
        H =ᵐ[volume.restrict c.target] Y →
        ∃ T : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ T c.target ∧
          (∀ w ∈ c.target, ∀ i, T w (b i) = H w i) ∧
          (∀ᵐ w ∂volume.restrict c.target, ∀ i, T w (F w i) = y (c.symm w) i) ∧
          ∀ U : Set (Model 4), IsOpen U → U ⊆ c.target →
            ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
              (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F w i) = y (c.symm w) i) →
              EqOn T T' U := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c j F mat b y Y H hH hHY
  have hopen : IsOpen c.target := isOpen_extChartAt_target p
  have hpoint : ∀ w ∈ c.target, ∀ v : Model 4,
      ∃ L : Model 4 →L[ℝ] ℝ,
        (∀ i, L (b i) = ∑ k : Fin 4, (mat (F w))⁻¹ k i * v k) ∧
        (∀ i, L (F w i) = v i) := by
    intro w hw v
    obtain ⟨r, hr, _, _, _, hball⟩ :=
      OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
        S hS hFrames p w hw
    have hcenter : w ∈ Metric.closedBall w r := Metric.mem_closedBall_self hr.le
    obtain ⟨L, hb, hf, _⟩ := (hball w hcenter).2.2.2 v
    exact ⟨L, hb, hf⟩
  have hfull : ∀ w ∈ c.target, ∀ v : Model 4,
      ∃ L : Model 4 →L[ℝ] ℝ, ∀ i, L (F w i) = v i := by
    intro w hw v
    obtain ⟨L, _, hL⟩ := hpoint w hw v
    exact ⟨L, hL⟩
  let v : Model 4 → Model 4 := fun w => y (c.symm w)
  have hreal : ∀ w ∈ c.target, ∃ L : Model 4 →L[ℝ] ℝ,
      (∀ i, L (b i) = Y w i) ∧ (∀ i, L (F w i) = v w i) :=
    fun w hw => hpoint w hw (v w)
  let T : Model 4 → Model 4 →L[ℝ] ℝ := fun w => synthesize (H w)
  have hT : ContDiffOn ℝ ∞ T c.target := synthesize_smooth c.target H hH
  have hread : ∀ᵐ w ∂volume.restrict c.target, ∀ i, T w (F w i) = v w i :=
    realize_ae c.target hopen.measurableSet F v H Y hreal hHY
  refine ⟨T, hT, ?_, hread, ?_⟩
  · intro w _ i
    exact synthesize_basis (H w) i
  · intro U hU hsub R hR hr
    exact unique_on_subdomain c.target U hU hsub F v hfull T R
      hT.continuousOn hR hread hr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ y : P → Model 4,
      let Y := fun (w : Model 4) (i : Fin 4) =>
        ∑ k : Fin 4, (mat (F w))⁻¹ k i * y (c.symm w) k;
      ∀ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) c.target) →
        H =ᵐ[volume.restrict c.target] Y →
        ∃ T : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ T c.target ∧
          (∀ w ∈ c.target, ∀ i, T w (b i) = H w i) ∧
          (∀ᵐ w ∂volume.restrict c.target, ∀ i, T w (F w i) = y (c.symm w) i) ∧
          ∀ U : Set (Model 4), IsOpen U → U ⊆ c.target →
            ∀ T' : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn T' U →
              (∀ᵐ w ∂volume.restrict U, ∀ i, T' w (F w i) = y (c.symm w) i) →
              EqOn T T' U := one_regular_chart_recovers_its_true_smooth_linear_covector.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartRecoversItsTrueSmoothLinearCovector
