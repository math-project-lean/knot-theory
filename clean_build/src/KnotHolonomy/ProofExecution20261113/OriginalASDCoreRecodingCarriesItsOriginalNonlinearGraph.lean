import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointNativeGraph

/-!
The original closed ASD graph transports forward along a recoding of the
same physical smooth cores that preserves their L² jet distances.
-/

noncomputable section
open Set Function
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCoreRecodingCarriesItsOriginalNonlinearGraph

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

universe u

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private abbrev Core (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :=
  ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k

private abbrev Sobolev (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :=
  ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k

private abbrev jet (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :=
  ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k

private abbrev includeCore (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :=
  ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k

private abbrev coreGraph (S : ASDSetup.Raw.{u} d ν omega) :=
  ASDClosedGraph.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)

private theorem completionEquiv_coe (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ)
    (a : Core S p k) :
    AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
        (a : ASDDomains.SobolevCompletion S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k) =
      includeCore S p k a := by
  apply Subtype.ext
  exact UniformSpace.Completion.extension_coe
    (show Isometry (jet S p k) from Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous a

private theorem extendRecoding (S R : ASDSetup.Raw.{u} d ν omega) (p k : ℕ)
    (f : Core S p k → Core R p k)
    (hDist : ∀ j a b,
      dist ((jet R p k (f a)) j) ((jet R p k (f b)) j) =
        dist ((jet S p k a) j) ((jet S p k b) j)) :
    ∃ T : Sobolev S p k → Sobolev R p k, Isometry T ∧
      ∀ a, T (includeCore S p k a) = includeCore R p k (f a) := by
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (jet R p k (f a)) (jet R p k (f b)) =
      dist (jet S p k a) (jet S p k b)
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [PiLp.sub_apply, ← dist_eq_norm] using
      congrArg (fun x : ℝ => x ^ 2) (hDist j a b)
  let eS := AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  let eR := AdjointNativeGraph.oldCompletionEquiv R.bundle R.adjoint R.atlas
    R.metricData.metric R.measure R.reference.val.val R.nativeAdjoint p k
  refine ⟨eR ∘ UniformSpace.Completion.map f ∘ eS.symm,
    eR.isometry.comp (hf.completion_map.comp eS.symm.isometry), ?_⟩
  intro a
  change eR (UniformSpace.Completion.map f (eS.symm (includeCore S p k a))) = _
  rw [← completionEquiv_coe S p k a]
  change eR (UniformSpace.Completion.map f (eS.symm (eS _))) = _
  rw [IsometryEquiv.symm_apply_apply, UniformSpace.Completion.map_coe hf.uniformContinuous]
  exact completionEquiv_coe R p k (f a)

section ZeroCore

open Bundle Manifold MeasureTheory CovariantSobolev
open scoped ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

section Tensor

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model n) X]
variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
variable (g : SmoothMetric (n := n) X) (D : CovariantDerivative (𝓡 n) A V)

private theorem covariantStep_zero (s : ℕ) :
    covariantStep A g D s (0 : TensorOnFields (n := n) (V := V) s) = 0 := by
  funext Y q
  simp [covariantStep, CovariantDerivative.zero]

private theorem iteratedCovariantJet_zero (p j : ℕ) :
    iteratedCovariantJet A g D (0 : Tensor (n := n) (V := V) p) j = 0 := by
  induction j with
  | zero => funext Y q; simp [iteratedCovariantJet]
  | succ j ih => simp only [iteratedCovariantJet, ih, covariantStep_zero]

variable [IsManifold (𝓡 n) ∞ X] in
private theorem weightedJet_zero {r : ℕ} (b : Module.Basis (Fin r) ℝ A)
    (w : X → ℝ) (p j : ℕ) :
    weightedJet A g D b w (0 : Tensor (n := n) (V := V) p) j = 0 := by
  have hJet (q : X) (v : Fin (tensorRank p j) → TangentSpace (𝓡 n) q) :
      jetAt A g D (0 : Tensor (n := n) (V := V) p) j q v = 0 := by
    simp [jetAt, iteratedCovariantJet_zero]
  funext q
  apply WithLp.ofLp_injective 2
  funext index
  simp [weightedJet, hJet, metricFiberCoefficient]

private theorem smoothTensor_zero (p : ℕ) :
    SmoothTensor A (0 : Tensor (n := n) (V := V) p) := by
  intro q index
  apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model n => (0 : A)) _).congr
  intro z hz
  simp only [Pi.zero_apply, zero_apply]
  simpa only [Bundle.zeroSection] using
    congrArg (fun t : X × A => t.2) ((trivializationAt A V q).zeroSection ℝ hz.2)

end Tensor

private def actualZeroCore (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :
    Core S p k := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  refine ⟨⟨0, smoothTensor_zero ASDAdjoint.AdjointModel p, ?_⟩, ?_⟩
  · intro j
    rw [weightedJet_zero]
    exact MemLp.zero
  · intro chart
    refine ⟨0, contDiffOn_const, ?_, ?_⟩
    · intro z v
      simp only [Pi.zero_apply, zero_apply, map_zero]
    · intro j z hz v
      simp only [Pi.zero_apply, zero_apply, map_zero]

private theorem actualZeroCore_jet (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :
    (includeCore S p k (actualZeroCore S p k)).val = 0 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  change jet S p k (actualZeroCore S p k) = 0
  unfold jet ASDDomains.jetMap
  apply WithLp.ofLp_injective 2
  funext j
  simp [jetLpMap, actualZeroCore, weightedJet_zero]

end ZeroCore


/-- Preserve the actual unweighted ASD graph and its original zero fiber under
recoding of the same physical tensors and their finite L² jets. -/
theorem same_physical_adjoint_core_recoding_carries_the_original_graph_forward
    (S : ASDSetup.Raw.{u} d ν omega)
    (J' : ASDAdjoint.Geometry S.bundle)
    (D' : ASDAdjoint.NativeAdjointConnection S.bundle J' S.reference.val.val) :
    let R : ASDSetup.Raw.{u} d ν omega := { S with adjoint := J', nativeAdjoint := D' }
    ∀ (F : ∀ p k, Core S p k → Core R p k),
      (∀ p k a, (F p k a).val.val = a.val.val) →
      (∀ p k j a b, dist ((jet R p k (F p k a)) j) ((jet R p k (F p k b)) j) =
        dist ((jet S p k a) j) ((jet S p k b) j)) →
      ∃ L : S.Configuration → R.Configuration,
      ∃ M : Sobolev S 2 (S.order - 2) → Sobolev R 2 (S.order - 2),
        Isometry L ∧ Isometry M ∧
        (∀ a, L (includeCore S 1 (S.order - 1) a) =
          includeCore R 1 (S.order - 1) (F 1 (S.order - 1) a)) ∧
        (∀ b, M (includeCore S 2 (S.order - 2) b) =
          includeCore R 2 (S.order - 2) (F 2 (S.order - 2) b)) ∧
        (∀ a b,
          (a, b) ∈ ASDClosedGraph.OriginalNonlinearGraph S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference S.nativeAdjoint S.order →
          (L a, M b) ∈ ASDClosedGraph.OriginalNonlinearGraph R.bundle R.adjoint R.atlas
            R.metricData.metric R.measure R.reference R.nativeAdjoint R.order) ∧
        ∀ a : S.Solution, ∃ b : R.Solution, b.val = L a.val := by
  intro R F hVal hDist
  obtain ⟨L, hL, hLCore⟩ := extendRecoding S R 1 (S.order - 1) (F 1 (S.order - 1))
    (hDist 1 (S.order - 1))
  obtain ⟨M, hM, hMCore⟩ := extendRecoding S R 2 (S.order - 2) (F 2 (S.order - 2))
    (hDist 2 (S.order - 2))
  let Φ : S.Configuration × Sobolev S 2 (S.order - 2) →
      R.Configuration × Sobolev R 2 (S.order - 2) := fun x => (L x.1, M x.2)
  have hΦ : Continuous Φ :=
    (hL.continuous.comp continuous_fst).prodMk (hM.continuous.comp continuous_snd)
  have hCore : coreGraph S ⊆ Φ ⁻¹' coreGraph R := by
    intro x hx
    obtain ⟨a, b, C, ha, hb, hC, hB⟩ := hx
    have hxa : x.1 = includeCore S 1 (S.order - 1) a := Subtype.ext ha
    have hxb : x.2 = includeCore S 2 (S.order - 2) b := Subtype.ext hb
    have hConn :
        ASDClosedGraph.coreConnection R.bundle R.adjoint R.atlas R.metricData.metric
            R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) (F 1 (S.order - 1) a) =
          ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a := by
      unfold ASDClosedGraph.coreConnection ASDClosedGraph.coreDifference
      rw [hVal 1 (S.order - 1) a]
    refine ⟨F 1 (S.order - 1) a, F 2 (S.order - 2) b, C, ?_, ?_, ?_, ?_⟩
    · change (L x.1).val = _
      rw [hxa, hLCore]
      rfl
    · change (M x.2).val = _
      rw [hxb, hMCore]
      rfl
    · rw [hConn]
      exact hC
    · rw [hVal 2 (S.order - 2) b]
      exact hB
  have hGraph : closure (coreGraph S) ⊆ Φ ⁻¹' closure (coreGraph R) :=
    closure_minimal (hCore.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage hΦ)
  refine ⟨L, M, hL, hM, hLCore, hMCore, fun a b hab => hGraph hab, ?_⟩
  let zS := actualZeroCore S 2 (S.order - 2)
  let zR := actualZeroCore R 2 (S.order - 2)
  have hZero : F 2 (S.order - 2) zS = zR := by
    apply Subtype.ext
    apply Subtype.ext
    exact hVal 2 (S.order - 2) zS
  have hzS := actualZeroCore_jet S 2 (S.order - 2)
  have hzR := actualZeroCore_jet R 2 (S.order - 2)
  intro a
  obtain ⟨b, hb, hab⟩ := a.property
  have hbCore : b = includeCore S 2 (S.order - 2) zS :=
    Subtype.ext (hb.trans hzS.symm)
  have hMb : (M b).val = 0 := by
    rw [hbCore, hMCore, hZero]
    exact hzR
  exact ⟨⟨L a.val, M b, hMb, hGraph hab⟩, rfl⟩

#print axioms same_physical_adjoint_core_recoding_carries_the_original_graph_forward

end KnotHolonomy.ProofExecution20261113.OriginalASDCoreRecodingCarriesItsOriginalNonlinearGraph
