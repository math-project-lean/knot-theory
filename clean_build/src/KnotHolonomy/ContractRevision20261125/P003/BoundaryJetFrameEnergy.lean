import KnotHolonomy.ContractRevision20261125.P003.BoundaryJetAtReadback

/-! Exact all-order coefficient-energy readback for the original jetAt.
This uses finite ordered frame coefficients, never a multilinear operator
norm. Rank normalization only reindexes the finite ordered slots. The
inverse-Gram contraction theorem is the adopted I02 contraction formula.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryJetFrameEnergy
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryOriginalJetRanks

universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem sum_rank_cast {r s d : ℕ} (h : r = s) (F : (Fin r → Fin d) → ℝ) :
    (∑ index : Fin r → Fin d, F index) =
      ∑ index : Fin s → Fin d, F (fun j => index (Fin.cast h j)) := by
  cases h
  rfl

def frameJetEnergy (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p d : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (k : ℕ) (q : M)
    (frame : Fin d → TangentSpace (𝓡 n) q) : ℝ :=
  ∑ index : Fin (tensorRank p k) → Fin d,
    ‖jetAt H g Aconn a k q (fun j => frame (index j))‖ ^ 2

/-- Any proved tensor readback yields the same exact original coefficient
energy in the corresponding physical and native frames. -/
theorem frameJetEnergy_eq_ordered (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p d : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (k : ℕ) (q : M)
    (frame : Fin d → TangentSpace (𝓡 n) q)
    (rho : TangentSpace (𝓡 n) q →L[ℝ] NativeE d)
    (e : H ≃ₗᵢ[ℝ] H) (T : NativeOrdered d (p+k) H)
    (hread : ∀ v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q,
      e (jetAt H g Aconn a k q v) = T
        (fun j => rho (v (Fin.cast (tensorRank_eq_add p k).symm j)))) :
    frameJetEnergy g Aconn a k q frame =
      orderedCoefficientEnergy (fun i => rho (frame i)) T := by
  unfold frameJetEnergy
  rw [sum_rank_cast (tensorRank_eq_add p k)]
  apply Finset.sum_congr rfl
  intro index hi
  have h := hread (fun j => frame (index (Fin.cast (tensorRank_eq_add p k) j)))
  have hn := congrArg (fun z : H => ‖z‖ ^ 2) h
  simpa only [LinearIsometryEquiv.norm_map, Fin.cast_cast, Fin.cast_refl, id_eq] using hn

variable {Base : Type w} [TopologicalSpace Base] [T2Space Base]
  {Atlas : NativeAtlasData Base}

/-- A frame with the actual inverse-Gram contraction gives precisely the
adopted I02 intrinsic ordered energy at every tensor rank, including zero. -/
theorem orderedEnergy_eq_intrinsic_of_inverseGram
    (g : NativeMetricData Atlas) (i : Atlas.Chart) (x : Atlas.Model)
    (frame : Fin Atlas.dimension → Atlas.Model)
    (hframe : ∀ j k : Fin Atlas.dimension,
      (∑ s : Fin Atlas.dimension,
        orderedFrameCoordinates frame j s * orderedFrameCoordinates frame k s) =
      (KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin Atlas.dimension) ℝ).toBasis (g.tensor i x))⁻¹ j k)
    {q : ℕ} (T : NativeOrdered Atlas.dimension q H) :
    orderedCoefficientEnergy frame T = nativeOrderedPairing (V := fun _ => H) g i x T T := by
  have h := ordered_frame_inner_contraction frame T T
  simpa only [real_inner_self_eq_norm_sq,hframe,orderedCoefficientEnergy,nativeOrderedPairing] using h

theorem orderedEnergy_eq_nativeFrame_of_inverseGram
    (g : NativeMetricData Atlas) (i : Atlas.Chart) (x : Atlas.Model) (hx : x ∈ Atlas.domain i)
    (frame : Fin Atlas.dimension → Atlas.Model)
    (hframe : ∀ j k : Fin Atlas.dimension,
      (∑ s : Fin Atlas.dimension,
        orderedFrameCoordinates frame j s * orderedFrameCoordinates frame k s) =
      (KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin Atlas.dimension) ℝ).toBasis (g.tensor i x))⁻¹ j k)
    {q : ℕ} (T : NativeOrdered Atlas.dimension q H) :
    orderedCoefficientEnergy frame T =
      orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame Atlas g i x) T :=
  (orderedEnergy_eq_intrinsic_of_inverseGram g i x frame hframe T).trans
    (nativeOrderedEnergy_eq_intrinsic (V := fun _ => H) g i x hx T).symm

#print axioms frameJetEnergy_eq_ordered
#print axioms orderedEnergy_eq_intrinsic_of_inverseGram

end KnotHolonomy.ContractRevision20261125.P003.BoundaryJetFrameEnergy
