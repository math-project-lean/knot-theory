import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01CoordinateExteriorNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01WithinD
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
variable (I : ModelWithCorners ℝ E H)
variable [IsManifold I ∞ M]

theorem rawPullback_id (k : ℕ) (a : PointForms (M := M) I k) :
    rawPullback I I id k a = a := by
  funext p
  unfold rawPullback
  change (a p).compContinuousLinearMap (mfderiv I I id p) = a p
  rw [mfderiv_id]
  rfl

theorem nativeCoordinate_rawD_center (k : ℕ) (a : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I (k+1) (nativeRawD I k a) p ((extChartAt I p) p) =
      extDerivWithin (nativeCoordinate I k a p) (extChartAt I p).target ((extChartAt I p) p) := by
  let e := extChartAt I p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : e p ∈ e.target := e.map_source hps
  have h := nativeCoordinate_localD_at I k a p (e p) hz
  have hsec : e.symm (e p) = p := e.left_inv hps
  change (localDAt I k a p (e.symm (e p))).compContinuousLinearMap _ = _ at h
  change (localDAt I k a (e.symm (e p)) (e.symm (e p))).compContinuousLinearMap _ = _
  rw [hsec] at h ⊢
  exact h

theorem nativeCoordinate_nativeRawD (k : ℕ) (a : NativeSmooth (M := M) I k)
    (p : M) (z : E) (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I (k+1) (nativeRawD I k a.val) p z =
      extDerivWithin (nativeCoordinate I k a.val p) (extChartAt I p).target z := by
  let q := (extChartAt I p).symm z
  let b := extChartAt I q
  have hq : q ∈ b.source := mem_extChartAt_source q
  have hU : z ∈ mapDomain I I id p q := ⟨hz,hq⟩
  have hF : ContMDiff I I ∞ (id : M → M) := contMDiff_id
  have ht := nativeCoordinate_rawPullback I I hF p q (k+1) (nativeRawD I k a.val) hU
  rw [rawPullback_id] at ht
  have hD := nativePullback_local_D I I hF p q k a z hU
  rw [rawPullback_id] at hD
  have hv : coordMap I I id p q z = b q := rfl
  rw [hv] at ht hD
  rw [nativeCoordinate_rawD_center] at ht
  exact ht.trans hD.symm

theorem nativeRawD_smooth (k : ℕ) (a : NativeSmooth (M := M) I k) :
    nativeRawD I k a.val ∈ NativeSmooth (M := M) I (k+1) := by
  intro p
  exact (withinD_smooth (uniqueDiffOn_extChartAt_target p) (a.property p)).congr
    (fun z hz => nativeCoordinate_nativeRawD I k a p z hz)

theorem nativeCoordinate_at_center (k : ℕ) (a : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k a p ((extChartAt I p) p) =
      (a p).compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt I p) p)).symm.toContinuousLinearMap := by
  let e := extChartAt I p
  have hi := mfderivWithin_range_extChartAt_symm (I := I) (x := p)
  have hps : p ∈ e.source := mem_extChartAt_source p
  unfold nativeCoordinate
  change (a (e.symm (e p))).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e p) ∘SL _) = _
  change mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e p) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E) (e p)) at hi
  rw [hi, e.left_inv hps]
  rfl

theorem nativeCoordinate_center_injective (k : ℕ) (p : M)
    {a b : PointForms (M := M) I k}
    (h : nativeCoordinate I k a p ((extChartAt I p) p) =
      nativeCoordinate I k b p ((extChartAt I p) p)) : a p = b p := by
  simp only [nativeCoordinate_at_center] at h
  ext v
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt I p) p)
  have h' := congrArg (fun f : E [⋀^Fin k]→L[ℝ] ℂ => f (fun j => A (v j))) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h'
  exact h'

#print axioms nativeCoordinate_nativeRawD
#print axioms nativeRawD_smooth
#print axioms nativeCoordinate_center_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
