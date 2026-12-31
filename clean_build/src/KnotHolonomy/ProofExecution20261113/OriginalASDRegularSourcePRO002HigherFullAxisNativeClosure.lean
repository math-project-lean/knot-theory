import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherUniformFullAxisCores

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherNativeLimitTools
open OriginalASDRegularSourcePRO002HigherUniformFullAxisCores
open OriginalASDRegularSourcePRO002HigherSupportGeometry
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private eLpNorm_eq_of_lp_read ofReal_ordered_norm_sum ordered_sub from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
universe u

/-- Actual integer-deck invariance saturates a cover support under the literal
uniformizing map, using its original off-axis fibers. -/
theorem same_actual_deck_invariant_cover_support_is_saturated
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    ∀ (s : Completion.Surface disk) (Q : Set (Model 4)),
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : Model 4), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z).val ∈
          ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart '' Q ↔ z.val ∈ Q := by
  letI := S.completion.ambientCharts
  intro s Q hQU hInv z
  constructor
  · rintro ⟨w,hw,hwz⟩
    have hwOff : w ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := by
      refine ⟨hQU hw,?_⟩
      rw [hwz]
      exact (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z).property
    let wz : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := ⟨w,hwOff⟩
    have hPoint : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z =
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart wz := Subtype.ext hwz.symm
    obtain ⟨j,hj⟩ := actual_original_cover_point_fibers_are_integer_deck S.bundle
      (S.atlas.charts s) wz z hPoint
    rw [hj]
    exact hInv j w hw
  · intro hz
    exact ⟨z.val,hz,rfl⟩

/-- Uniform bounds on the actual descended smooth cores turn convergence of
all ordered coordinate reads into convergence in the same native Sobolev
closure. Difference cores use the original core addition and scalar action. -/
theorem same_uniform_actual_core_bounds_close_full_axis_coordinate_approximations
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let deriv := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i)
      let iter := fun (word : List (Fin 4)) (f : V → A) => List.foldr deriv f word
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (Q : Set V) (coord : Fc ≃L[ℝ] A),
      let flat := (volume : Measure V).restrict Q
      ∀ N : ENNReal, N ≠ ⊤ →
        (∀ (theta : V → Fc), ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
          (∀ (j : ℤ) (z : V) (v : Fin p → V),
            theta (ASDAdjoint.deckCoordinates ν j z)
              (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                C.isotropy j (theta z v)) →
          ∃ a : Core, a.val.val = actualOriginalCoverTensorDescend S hGeom s p theta ∧
            ∀ l : Fin (k+1),
              eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val l.val)
                2 S.measure ≤
              N * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                eLpNorm (iter (List.ofFn a) (coord ∘ theta)) 2 flat) →
        ∀ (theta : ℕ → V → Fc),
          (∀ n, ContDiff ℝ ∞ (theta n)) →
          (∀ n, tsupport (theta n) ⊆ Q) →
          (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
            theta n (ASDAdjoint.deckCoordinates ν j z)
              (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                C.isotropy j (theta n z v)) →
          ∀ (approx : List (Fin 4) → ℕ → Lp A 2 flat)
            (jets : List (Fin 4) → Lp A 2 flat),
            (∀ w, w.length ≤ k → ∀ n,
              (fun z => approx w n z) =ᵐ[flat] iter w (coord ∘ theta n)) →
            (∀ w, w.length ≤ k → Tendsto (approx w) atTop (𝓝 (jets w))) →
            ∃ a : ℕ → Core,
              (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
              ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k,
                Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                  atTop (𝓝 x) ∧
                ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
                  (((k+1 : ℕ) : ℝ) * N.toReal) *
                    ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k C V Fc A dir deriv iter Core Q coord flat N hN hCore
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  intro theta hTheta hSupport hDeck approx jets hRead hLim
  choose a hSame hBound using fun n => hCore (theta n) (hTheta n) (hSupport n) (hDeck n)
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let D : ℝ := ((k+1 : ℕ) : ℝ) * N.toReal
  have hEstimate (b : Core) (eta : V → Fc) (f : List (Fin 4) → Lp A 2 flat)
      (hf : ∀ w, w.length ≤ k → (fun z => f w z) =ᵐ[flat] iter w (coord ∘ eta))
      (hb : ∀ l : Fin (k+1),
        eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l.val)
          2 S.measure ≤ N * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4,
            eLpNorm (iter (List.ofFn i) (coord ∘ eta)) 2 flat) :
      ‖embed b‖ ≤ D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖f (List.ofFn i)‖ := by
    have hSum :
        (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4,
          eLpNorm (iter (List.ofFn i) (coord ∘ eta)) 2 flat) =
        ENNReal.ofReal (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖f (List.ofFn i)‖) := by
      rw [ofReal_ordered_norm_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact eLpNorm_eq_of_lp_read (hf (List.ofFn i)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt))
    have hSlots (l : Fin (k+1)) :
        eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l.val)
          2 S.measure ≤ N * ENNReal.ofReal
            (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖f (List.ofFn i)‖) := by
      rw [← hSum]
      exact hb l
    have hNorm := same_original_core_jet_norm_of_literal_slot_bounds S p k b N
      (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖f (List.ofFn i)‖) hN
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hSlots
    simpa only [embed,D,mul_assoc] using hNorm
  have hNorm (n : ℕ) : ‖embed (a n)‖ ≤
      D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖approx (List.ofFn i) n‖ :=
    hEstimate (a n) (theta n) (fun w => approx w n) (fun w hw => hRead w hw n) (hBound n)
  let addCore := core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let smulCore := core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  have hDiff (n r : ℕ) : ‖embed (a n) - embed (a r)‖ ≤
      D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4,
        ‖approx (List.ofFn i) n - approx (List.ofFn i) r‖ := by
    have hSubDeck : ∀ (j : ℤ) (z : V) (v : Fin p → V),
        (theta n - theta r) (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            C.isotropy j ((theta n - theta r) z v) := by
      intro j z v
      change theta n _ _ - theta r _ _ = C.isotropy j (theta n z v - theta r z v)
      rw [hDeck n,hDeck r,map_sub]
    have hSubSupport : tsupport (theta n - theta r) ⊆ Q :=
      (tsupport_sub (theta n) (theta r)).trans (Set.union_subset (hSupport n) (hSupport r))
    obtain ⟨b,hbSame,hbBound⟩ := hCore (theta n - theta r) ((hTheta n).sub (hTheta r))
      hSubSupport hSubDeck
    have hSubCore : b = addCore (a n) (smulCore (-1) (a r)) := by
      apply Subtype.ext
      apply Subtype.ext
      change b.val.val = fun q => (a n).val.val q + (-1 : ℝ) • (a r).val.val q
      rw [hbSame,hSame n,hSame r]
      rw [same_actual_full_tensor_descent_preserves_subtraction S hGeom s p
        (theta n) (theta r) (hDeck n) (hDeck r)]
      funext q
      simp only [Pi.sub_apply,sub_eq_add_neg]
      exact congrArg
        (fun t => actualOriginalCoverTensorDescend S hGeom s p (theta n) q + t)
        (neg_one_smul ℝ (actualOriginalCoverTensorDescend S hGeom s p (theta r) q)).symm
    have hEmbed : embed b = embed (a n) - embed (a r) := by
      rw [hSubCore]
      change ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (addCore (a n) (smulCore (-1) (a r))) = _
      rw [jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
        jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k]
      simp only [embed,neg_one_smul,sub_eq_add_neg]
    have hCoordSub : coord ∘ (theta n - theta r) = coord ∘ theta n - coord ∘ theta r := by
      funext z
      exact map_sub coord (theta n z) (theta r z)
    have hOrderedSub (w : List (Fin 4)) :
        iter w (coord ∘ (theta n - theta r)) =
          iter w (coord ∘ theta n) - iter w (coord ∘ theta r) := by
      rw [hCoordSub]
      exact ordered_sub (coord.contDiff.comp (hTheta n)) (coord.contDiff.comp (hTheta r)) w
    have hSubRead (w : List (Fin 4)) (hw : w.length ≤ k) :
        (fun z => (approx w n - approx w r) z) =ᵐ[flat]
          iter w (coord ∘ (theta n - theta r)) := by
      filter_upwards [Lp.coeFn_sub (approx w n) (approx w r),hRead w hw n,hRead w hw r]
        with z hz hn hr
      rw [hz]
      change approx w n z - approx w r z = _
      rw [hn,hr]
      exact (congrFun (hOrderedSub w) z).symm
    rw [← hEmbed]
    exact hEstimate b (theta n - theta r) (fun w => approx w n - approx w r) hSubRead hbBound
  obtain ⟨x,hx,hxNorm⟩ :=
    same_original_core_cauchy_limit_belongs_to_its_native_sobolev_closure S p k a
      (Lp A 2 flat) D approx jets hLim hNorm hDiff
  exact ⟨a,hSame,x,hx,hxNorm⟩

/-- The actual original finite coordinate operator and physical measure
comparison supply the bounds in the preceding limit theorem. The native
cores and their limit use the original Raw data, with no added frame
measurability assumption. Full source support is the already identified
consequence required after a genuine original right parametrix. -/
theorem same_full_actual_source_support_returns_original_native_full_axis_limits
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ), S.measure (actualSourceCoreCommonZeroSet S m) = 0 →
      ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      ∀ (p : ℕ),
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let deriv := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i)
      let iter := fun (word : List (Fin 4)) (f : V → A) => List.foldr deriv f word
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => dir (i.1 j)))).ofLp i.2) ∧
      ∀ (k : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
        let flat := (volume : Measure V).restrict Q
        let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k
        ∃ N : ENNReal, 0 < N ∧ N ≠ ⊤ ∧
          ∀ (theta : ℕ → V → Fc),
            (∀ n, ContDiff ℝ ∞ (theta n)) →
            (∀ n, tsupport (theta n) ⊆ Q) →
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta n z v)) →
            ∀ (approx : List (Fin 4) → ℕ → Lp A 2 flat)
              (jets : List (Fin 4) → Lp A 2 flat),
              (∀ w, w.length ≤ k → ∀ n,
                (fun z => approx w n z) =ᵐ[flat] iter w (coord ∘ theta n)) →
              (∀ w, w.length ≤ k → Tendsto (approx w) atTop (𝓝 (jets w))) →
              ∃ a : ℕ → Core,
                (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
                ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                  S.measure S.reference.val.val S.nativeAdjoint p k,
                  Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                    atTop (𝓝 x) ∧
                  ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
                    (((k+1 : ℕ) : ℝ) * N.toReal) *
                      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull s C V U phi Z pc p Fc A dir deriv iter
  obtain ⟨coord,hCoord,hUniform⟩ :=
    same_full_actual_source_support_supplies_uniform_native_full_axis_core_bounds
      S hGeom TY hTY IY targetFrame hRead m hNull s p
  refine ⟨coord,hCoord,?_⟩
  intro k Q hQ hQU hInv flat Core
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨N,hN,hNtop,hCores⟩ := hUniform k Q hQ hQU hSat
  refine ⟨N,hN,hNtop,?_⟩
  apply same_uniform_actual_core_bounds_close_full_axis_coordinate_approximations
    S hGeom s p k Q coord N hNtop
  intro theta hTheta hSupport hDeck
  obtain ⟨a,hSame,_,_,hBound⟩ := hCores theta hTheta hSupport hDeck
  refine ⟨a,hSame,?_⟩
  intro l
  simpa only [hSame] using hBound l

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
