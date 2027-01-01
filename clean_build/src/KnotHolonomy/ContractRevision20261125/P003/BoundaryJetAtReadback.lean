import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetReadback

/-!
Evaluation of the exact original CovariantSobolev.jetAt, including its
literal FiberBundle.extend choices. A common open neighbourhood for the
finitely many native extensions is derived. Only primitive first-order
geometric readbacks are collected in the internal adapter below.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryJetAtReadback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryOriginalJetRanks BoundaryOrderedJetReadback

universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_common_smooth_extensions {r : ℕ} (q : M)
    (v : Fin r → TangentSpace (𝓡 n) q) :
    ∃ V : Set M, IsOpen V ∧ q ∈ V ∧
      ∀ j, SmoothVectorOn V (FiberBundle.extend (Model n) (v j)) := by
  have h : ∀ j : Fin r, ∃ V : Set M, IsOpen V ∧ q ∈ V ∧
      SmoothVectorOn V (FiberBundle.extend (Model n) (v j)) := by
    intro j
    obtain ⟨W,hW,hs⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 n) (Model n) (k := ∞) (v j)
    obtain ⟨V,hVW,hV,hq⟩ := mem_nhds_iff.mp hW
    exact ⟨V,hV,hq,hs.mono hVW⟩
  choose V hV hq hsm using h
  refine ⟨⋂ j, V j,isOpen_iInter_of_finite hV,mem_iInter.mpr hq,?_⟩
  intro j
  exact (hsm j).mono (iInter_subset V j)

variable {Base : Type w} [TopologicalSpace Base] [T2Space Base]
  {Atlas : NativeAtlasData Base}

/-- Internal first-order geometry interface. It contains neither a jet
family, higher-order identity, norm bound, nor an integrability assertion. -/
structure PrimitiveChartReadback
    (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    (C : LocalConnectionCoefficients Atlas (fun _ => H)) (i : Atlas.Chart)
    (P : Atlas.Model → M)
    (rho : (x : Atlas.Model) → TangentSpace (𝓡 n) (P x) →L[ℝ] Atlas.Model)
    (e : Atlas.Model → H →L[ℝ] H) (U : Set Atlas.Model) : Prop where
  domain_open : IsOpen U
  domain_sub : U ⊆ Atlas.domain i
  projection_continuous : ContinuousOn P U
  scalar_smooth : ∀ V : Set M, IsOpen V →
    ∀ (f : M → H) (X : VectorField (n := n) (M := M)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ f V → SmoothVectorOn V X →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => Aconn f q (X q)) V
  lc_smooth : ∀ V : Set M, IsOpen V → ∀ Y X : VectorField (n := n) (M := M),
    SmoothVectorOn V Y → SmoothVectorOn V X → SmoothVectorOn V (leviCivitaFormula g Y X)
  coordinate_smooth : ∀ V : Set M, IsOpen V →
    ∀ X : VectorField (n := n) (M := M), SmoothVectorOn V X →
      ∀ x ∈ U, P x ∈ V → DifferentiableAt ℝ (fun y => rho y (X (P y))) x
  scalar_readback : ∀ V : Set M, IsOpen V →
    ∀ (f : M → H) (X : VectorField (n := n) (M := M)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ f V → SmoothVectorOn V X → ∀ x ∈ U, P x ∈ V →
        e x (Aconn f (P x) (X (P x))) =
          fderiv ℝ (fun y => e y (f (P y))) x (rho x (X (P x))) +
            C.coefficient i x (rho x (X (P x))) (e x (f (P x)))
  lc_readback : ∀ V : Set M, IsOpen V → ∀ Y X : VectorField (n := n) (M := M),
    SmoothVectorOn V Y → SmoothVectorOn V X → ∀ x ∈ U, P x ∈ V →
      rho x (leviCivitaFormula g Y X (P x)) =
        fderiv ℝ (fun y => rho y (Y (P y))) x (rho x (X (P x))) +
          C.christoffel i x (rho x (X (P x))) (rho x (Y (P x)))

variable {B : NativeAdjointData Atlas (fun _ => H)} {p : ℕ}
  {R : NativeOrderedTensorData Atlas (fun _ => H) B p}

/-- Exact pointwise identification with the original jetAt. The original
extension of each tangent vector is used, with no extension-independence
assumption or field supplied by the caller. -/
theorem original_jetAt_readback
    (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    (a : Tensor (n := n) (V := fun _ : M => H) p)
    (s : NativeCompactCore.Core Atlas (fun _ => NativeOrdered Atlas.dimension p H)
      R.toNativeLinearTransport)
    (C : LocalConnectionCoefficients Atlas (fun _ => H)) (i : Atlas.Chart)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (Atlas.domain j))
    (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (Atlas.domain j))
    (P : Atlas.Model → M)
    (rho : (x : Atlas.Model) → TangentSpace (𝓡 n) (P x) →L[ℝ] Atlas.Model)
    (e : Atlas.Model → H →L[ℝ] H) (U : Set Atlas.Model)
    (D : PrimitiveChartReadback g Aconn C i P rho e U)
    (hbase : ∀ V : Set M, IsOpen V → ∀ X : Fin p → VectorField (n := n) (M := M),
      (∀ j, SmoothVectorOn V (X j)) →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => a q (fun j => X j q)) V)
    (hzero : ∀ (x : Atlas.Model), x ∈ U →
      ∀ v : Fin p → TangentSpace (𝓡 n) (P x),
        e x (a (P x) v) = s.val i x (fun j => rho x (v j)))
    (k : ℕ) (x : Atlas.Model) (hx : x ∈ U)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) (P x)) :
    e x (jetAt H g Aconn a k (P x) v) =
      orderedCovariantTensorJet C s k i x
        (fun j => rho x (v (Fin.cast (tensorRank_eq_add p k).symm j))) := by
  obtain ⟨V,hV,hqV,hv⟩ := exists_common_smooth_extensions (P x) v
  let U' := U ∩ P ⁻¹' V
  have hU' : IsOpen U' := D.projection_continuous.isOpen_inter_preimage D.domain_open hV
  have hx' : x ∈ U' := ⟨hx,hqV⟩
  let X : Fin (p+k) → VectorField (n := n) (M := M) :=
    fun j => FiberBundle.extend (Model n) (v (Fin.cast (tensorRank_eq_add p k).symm j))
  have hX : ∀ j, SmoothVectorOn V (X j) := fun j => hv _
  have h := nativeJet_readback g Aconn a s C i hC hΓ P rho e U' hU'
    (fun _ hy => D.domain_sub hy.1) V (hbase V hV) (D.scalar_smooth V hV)
    (D.lc_smooth V hV)
    (fun Y hY y hy => D.coordinate_smooth V hV Y hY y hy.1 hy.2)
    (fun f Y hf hY y hy => D.scalar_readback V hV f Y hf hY y hy.1 hy.2)
    (fun Y Z hY hZ y hy => D.lc_readback V hV Y Z hY hZ y hy.1 hy.2)
    (fun y hy w => hzero y hy.1 w) k X hX x hx'
  have ho := nativeJet_eq_original g Aconn a k
    (fun j => FiberBundle.extend (Model n) (v j)) (P x)
  change nativeJet g Aconn a k X (P x) = jetAt H g Aconn a k (P x) v at ho
  rw [ho] at h
  simpa only [X, FiberBundle.extend_apply_self] using h

#print axioms exists_common_smooth_extensions
#print axioms original_jetAt_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryJetAtReadback
