import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07DecodedL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open Filter MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/-- Literal finite slot assembly, not an abstract equivalent surrogate. -/
theorem nativeCoefficientSlotDecoder_sum (q : ℕ) (i : A.Chart)
    (c : (Fin q → Fin A.dimension) → NativeE 3) :
    (∑ k, nativeCoefficientSlotDecoder A V B q i k (c k)) =
      (by
        letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
        exact alternatingCoefficientDecoder A.dimension q (V i)
          (fun k => (Geometry.GG37.nativeColour A V B i).symm (c k))) := by
  classical
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  change (∑ k, alternatingCoefficientDecoder A.dimension q (V i)
    ((ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin A.dimension => V i) k)
      ((Geometry.GG37.nativeColour A V B i).symm (c k)))) = _
  rw [← map_sum]
  congr 1
  funext k
  simp


theorem finiteLpSum_readback {d : ℕ} {W : Type v} [NormedAddCommGroup W]
    {ι : Type} (s : Finset ι) (f : ι → Lp W 2 (volume : Measure (NativeE d)))
    (g : ι → NativeE d → W) (h : ∀ k, (f k : NativeE d → W) =ᵐ[volume] g k) :
    ((∑ k ∈ s, f k : Lp W 2 volume) : NativeE d → W) =ᵐ[volume]
      (fun x => ∑ k ∈ s, g k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero W 2 (volume : Measure (NativeE d)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), h a, ih] with x hx hy hz
    change (f a + ∑ k ∈ s, f k : Lp W 2 volume) x = _
    rw [hx]
    change f a x + (∑ k ∈ s, f k : Lp W 2 volume) x = _
    rw [hy,hz]

theorem nativeDecodedL2Approximation_ae_smooth (q : ℕ) (i : A.Chart)
    (margin : ℝ) (hm : 0 < margin)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) (n : ℕ) :
    (nativeDecodedL2Approximation A V B q i margin hm u n : A.Model →
      NativeAlternating A.dimension q (V i)) =ᵐ[volume]
      nativeTensorCoefficientSmoothed A V B q i
        (NativeMollifierApproximation.approximationRadius margin n)
        (NativeMollifierApproximation.approximationRadius_pos margin hm n) u := by
  let ε := NativeMollifierApproximation.approximationRadius margin n
  have hε : 0 < ε := NativeMollifierApproximation.approximationRadius_pos margin hm n
  have hk : ∀ k : Fin q → Fin A.dimension,
      (((nativeCoefficientSlotDecoder A V B q i k).compLpL 2 volume
        (l2Mollify A.dimension 3 ε hε (u k))) : A.Model → NativeAlternating A.dimension q (V i)) =ᵐ[volume]
      (fun x => nativeCoefficientSlotDecoder A V B q i k
        (NativeMollifiers.smoothTest A.dimension 3 ε hε (u k) x)) := by
    intro k
    filter_upwards [(nativeCoefficientSlotDecoder A V B q i k).coeFn_compLpL
      (l2Mollify A.dimension 3 ε hε (u k)), l2Mollify_ae_smoothTest A.dimension 3 ε hε (u k)] with x hx hy
    rw [hx,hy]
  have hh := finiteLpSum_readback Finset.univ _ _ hk
  filter_upwards [hh] with x hx
  change (nativeDecodedL2 A V B q i (fun k => l2Mollify A.dimension 3 ε hε (u k))) x = _
  unfold nativeDecodedL2
  rw [hx]
  rw [nativeCoefficientSlotDecoder_sum]
  rfl

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeDecodedL2Approximation_ae_smooth
