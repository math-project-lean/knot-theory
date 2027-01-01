import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarFlowDeterminant
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The SAME global native flow locally equals a genuinely constructed
positive smooth local inverse chart. Equality is proved by parameter-uniform
native ODE uniqueness, not added as a chart-transition premise. -/
theorem actualGlobalFlow_local_oriented_germ (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (A : ℝ), 0 < A →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 A,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 A) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      ∃ W : Set (CapFilledCarrier x d n), IsOpen W ∧ p ∈ W ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧
      ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hv : LipschitzWith K v,
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
        (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv ∧
        q ∈ e.source ∧ q ∈ e.target ∧
        (∀ z ∈ e.source, (0 ≤ (e z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
          ((e z).ofLp 0 = 0 ↔ z.ofLp 0 = 0)) ∧
        MapsTo e (e.source ∩ positiveHalf4) (extChartAt I p).target ∧
        ContDiffOn ℝ ∞ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
          (e.source ∩ positiveHalf4) ∧
        ContDiffOn ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
          (e.target ∩ positiveHalf4) ∧
        ContDiff ℝ 1 v ∧
        v q = actualInwardEuclideanChartVector x d n hn p q ∧
        HasFDerivAt (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
          (collarLinear4 (v q)) q ∧
        0 < (fderiv ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) q).toLinearMap.det ∧
        ∀ b ∈ W ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 δ,
          γ (b,t) = (extChartAt I p).symm (ODE.globalSolution v hv (extChartAt I p b) t) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  dsimp only
  intro γ A hA hγ hi hd
  obtain ⟨v,K,hv,a,ha,hv1,hnear,hsmooth,hbox,e,he,hqs,hqt,hsign,hmap,heS,heT⟩ :=
    actualBoundary_local_smooth_inverse_with_native_flow x d n hn p hp
  obtain ⟨hs,hflow⟩ := actualSpecifiedFlow_native_smooth x d n hn p v K hv a ha hsmooth hbox
  obtain ⟨U,hU,hpU,η,hηeq,hηc,hη0,hηd,hηclock⟩ :=
    actualSpecifiedFlow_boundary_family x d n hn p hp v K hv a ha hs hflow
  let S := U ∩ actualBoundary x d n hn
  let τ := min A a
  have hτ : 0 < τ := lt_min hA ha
  have htA : Set.Ico 0 τ ⊆ Set.Ico 0 A :=
    fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hta : Set.Ico 0 τ ⊆ Set.Ico 0 a :=
    fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hps : p ∈ S := ⟨hpU,hp⟩
  obtain ⟨N,hN,δ,hδ,hδτ,heq⟩ := actualNativeBoundary_parametric_germ_unique
    x d n hn p hp S p hps γ η τ hτ
    (hγ.mono (fun z hz => ⟨hz.1.2,htA hz.2⟩))
    (hηc.mono (fun z hz => ⟨hz.1,hta hz.2⟩)) (hi p hp)
    (fun b hb => (hi b hb.2).trans (hη0 b hb).symm)
    (fun b hb t ht => (hd b hb.2 t (htA ht)).mono htA)
    (fun b hb t ht => (hηd b hb t (hta ht)).mono hta)
  obtain ⟨T,hT,hTN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  obtain ⟨W,hWsub,hW,hpW⟩ := mem_nhds_iff.mp (Filter.inter_mem hT (hU.mem_nhds hpU))
  have hzero : q.ofLp 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff).mp ((actualBoundary_model_readback x d n hn p).mp hp)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  have hqI : q ∈ range I := ⟨(chartAt (EuclideanHalfSpace 4) p) p,rfl⟩
  have hsame : v q = actualInwardEuclideanChartVector x d n hn p q :=
    mem_of_mem_nhdsWithin (a := q) (s := range I)
      (t := {z | v z = actualInwardEuclideanChartVector x d n hn p z}) hqI hnear
  have hvpos : 0 < (v q).ofLp 0 := by
    rw [hsame]
    exact actualInwardEuclideanChartVector_center_normal_pos x d n hn p hp
  have hder : HasFDerivAt (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (collarLinear4 (v q)) q := by
    rw [he]
    exact collarCoordinateFlow4_hasFDerivAt v hv hv1 q hzero
  have hdet : 0 < (fderiv ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) q).toLinearMap.det := by
    rw [hder.fderiv,collarLinear4_det]
    exact hvpos
  refine ⟨W,hW,hpW,δ,hδ,le_trans hδτ (min_le_left _ _),v,K,hv,e,
    he,hqs,hqt,hsign,hmap,heS,heT,hv1,hsame,hder,hdet,?_⟩
  intro b hb t ht
  have hbS : b ∈ S := ⟨(hWsub hb.1).2,hb.2⟩
  have hh := heq b ⟨hTN ⟨(hWsub hb.1).1,hbS⟩,hbS⟩ ht
  rw [hηeq] at hh
  exact hh

#print axioms actualGlobalFlow_local_oriented_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
