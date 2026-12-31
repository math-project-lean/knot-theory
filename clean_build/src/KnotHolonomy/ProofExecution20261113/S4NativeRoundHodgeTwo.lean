import KnotHolonomy.ProofExecution20261113.S4RoundWedgeMetricVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolume
import KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section

open Manifold Module
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeRoundHodgeTwo

private abbrev S4 := S4StereographicMetric.S4
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev WedgeTwo (p : S4) := ⋀[ℝ]^2 (Tangent p)

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B209:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f0e2a8952ea5_B209_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B209" then
    IO.FS.withFile "B209_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem two_add_two (p : S4) : 2 + 2 = Module.finrank ℝ (Tangent p) := by
  obtain ⟨b, _, _⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm

private theorem finiteTangent (p : S4) : Module.Finite ℝ (Tangent p) := by
  obtain ⟨b, _, _⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  exact Module.Finite.of_basis b

def roundHodgeTwo :
  ∀ p : S4StereographicMetric.S4,
    (⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) ≃ₗ[ℝ] (⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) :=
  fun p =>
    letI := finiteTangent p
    exteriorPower.hodgeStar (S4RoundWedgeMetricVolume.roundTangentBilinForm p)
      (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).2.1
      (S4RoundWedgeMetricVolume.outwardTopExteriorVolume p) (two_add_two p)

private theorem metric_hodge_eq_wedge (p : S4)
    (hn : 2 + 2 = Module.finrank ℝ (Tangent p)) (x : WedgeTwo p) :
    (S4RoundWedgeMetricVolume.roundTangentBilinForm p).exteriorPower 2 (roundHodgeTwo p x) =
      exteriorPower.wedgePairing (S4RoundWedgeMetricVolume.outwardTopExteriorVolume p) hn x := by
  letI := finiteTangent p
  let B := S4RoundWedgeMetricVolume.roundTangentBilinForm p
  let vol := S4RoundWedgeMetricVolume.outwardTopExteriorVolume p
  let hB := (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).2.1
  change B.exteriorPower 2 (exteriorPower.hodgeStar B hB vol hn x) =
    exteriorPower.wedgePairing vol hn x
  simp only [exteriorPower.hodgeStar, LinearEquiv.trans_apply,
    LinearEquiv.apply_ofBijective_symm_apply, LinearMap.toLinearMap_toPerfPair]

run_cmd recordBoundary "HODGE_DEFINITION_END"

private theorem volume_cast_apply {M : Type*} [AddCommGroup M] [Module ℝ M] {m n : ℕ}
    (h : m = n) (vol : (⋀[ℝ]^n M) →ₗ[ℝ] ℝ) (u : Fin m → M) :
    (h ▸ vol : (⋀[ℝ]^m M) →ₗ[ℝ] ℝ) (exteriorPower.ιMulti ℝ m u) =
      vol (exteriorPower.ιMulti ℝ n (u ∘ (finCongr h).symm)) := by
  subst n
  rfl

private theorem wedgePairing_ιMulti (p : S4) (u v : Fin 2 → Tangent p) :
    exteriorPower.wedgePairing (S4RoundWedgeMetricVolume.outwardTopExteriorVolume p) (two_add_two p)
        (exteriorPower.ιMulti ℝ 2 u) (exteriorPower.ιMulti ℝ 2 v) =
      S4OutwardRoundVolume.outwardRoundVolume p (Fin.append u v) := by
  let h := two_add_two p
  let vol := S4RoundWedgeMetricVolume.outwardTopExteriorVolume p
  have hwedge :
      exteriorPower.wedge ℝ (Tangent p) 2 2
          (exteriorPower.ιMulti ℝ 2 u) (exteriorPower.ιMulti ℝ 2 v) =
        exteriorPower.ιMulti ℝ 4 (Fin.append u v) := by
    apply Subtype.ext
    simp only [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  change exteriorPower.wedgePairing vol h (exteriorPower.ιMulti ℝ 2 u)
    (exteriorPower.ιMulti ℝ 2 v) = _
  simp only [exteriorPower.wedgePairing, LinearMap.compr₂_apply, hwedge]
  rw [volume_cast_apply h]
  let w : Fin (Module.finrank ℝ (Tangent p)) → Tangent p :=
    Fin.append u v ∘ (finCongr h).symm
  have htop := (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).2.2 w h.symm
  refine htop.trans ?_
  apply congrArg (S4OutwardRoundVolume.outwardRoundVolume p)
  funext j
  change Fin.append u v ((finCongr h).symm (finCongr h j)) = Fin.append u v j
  rw [Equiv.symm_apply_apply]

run_cmd recordBoundary "LITERAL_WEDGE_END"

private def deltaRows (R : Type*) [Zero R] [One R] {n : ℕ}
    (cols rows : Fin n → Fin 4) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if cols j = rows i then 1 else 0

private theorem deltaRows_cast {n : ℕ} (cols rows : Fin n → Fin 4) :
    (deltaRows ℤ cols rows).map (fun a => (a : ℝ)) = deltaRows ℝ cols rows := by
  ext i j
  by_cases h : cols j = rows i <;> simp [deltaRows, h]

private def orderedPair (i : Fin 6) : Fin 2 → Fin 4 :=
  ![ASDGeometry.pairFirst i, ASDGeometry.pairSecond i]

-- Integer Laplace expansion makes the small table kernel-computable.
private def laplaceDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      (-1) ^ (j : ℕ) * A 0 j * laplaceDet n (A.submatrix Fin.succ j.succAbove)

private theorem laplaceDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    laplaceDet n A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    simp only [laplaceDet, Matrix.det_succ_row_zero, ih]

private theorem labelTable :
    ∀ (i : Fin 6) (a b : Fin 4),
      laplaceDet 4 (deltaRows ℤ (Fin.append (orderedPair i) ![a, b]) id) =
        laplaceDet 2 (deltaRows ℤ (orderedPair (ASDGeometry.complementaryPair i)) ![a, b]) := by
  decide +kernel

private theorem delta_det_pair (i : Fin 6) (v : Fin 2 → Fin 4) :
    (deltaRows ℝ (Fin.append (orderedPair i) v) id).det =
      (deltaRows ℝ (orderedPair (ASDGeometry.complementaryPair i)) v).det := by
  have hv : (![v 0, v 1] : Fin 2 → Fin 4) = v := by
    funext j
    fin_cases j <;> rfl
  have h := labelTable i (v 0) (v 1)
  rw [hv, laplaceDet_eq, laplaceDet_eq] at h
  simpa only [Int.cast_det, deltaRows_cast] using congrArg (fun x : ℤ => (x : ℝ)) h

run_cmd recordBoundary "COMPLEMENT_LABEL_DETERMINANTS_END"

private theorem basis_wedgePairing (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (u v : Fin 2 → Fin 4) :
    exteriorPower.wedgePairing (S4RoundWedgeMetricVolume.outwardTopExteriorVolume p) (two_add_two p)
        (exteriorPower.ιMulti ℝ 2 (b ∘ u)) (exteriorPower.ιMulti ℝ 2 (b ∘ v)) =
      (deltaRows ℝ (Fin.append u v) id).det := by
  rw [wedgePairing_ιMulti]
  have happend : Fin.append (b ∘ u) (b ∘ v) = b ∘ Fin.append u v := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [Fin.append_left, Function.comp_apply]
    · intro k
      simp only [Fin.append_right, Function.comp_apply]
  rw [happend]
  change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap (b ∘ Fin.append u v) = _
  rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 b ho hb, Basis.det_apply]
  congr 1
  ext i j
  simp only [Basis.toMatrix_apply, deltaRows, Matrix.of_apply, Function.comp_apply, id_eq]
  exact b.repr_self_apply _ _

private theorem basis_metricPairing (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (u v : Fin 2 → Fin 4) :
    (S4RoundWedgeMetricVolume.roundTangentBilinForm p).exteriorPower 2
      (exteriorPower.ιMulti ℝ 2 (b ∘ u)) (exteriorPower.ιMulti ℝ 2 (b ∘ v)) =
      (deltaRows ℝ u v).det := by
  unfold LinearMap.BilinForm.exteriorPower
  rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  ext i j
  simp only [deltaRows, Matrix.of_apply, Function.comp_apply,
    (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).1, hb]

private theorem basis_hodgePair (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i : Fin 6) :
    roundHodgeTwo p (exteriorPower.ιMulti ℝ 2 (b ∘ orderedPair i)) =
      exteriorPower.ιMulti ℝ 2 (b ∘ orderedPair (ASDGeometry.complementaryPair i)) := by
  letI := finiteTangent p
  let B := S4RoundWedgeMetricVolume.roundTangentBilinForm p
  apply (B.bijective_exteriorPower 2 (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).2.1).injective
  let E : (Tangent p [⋀^Fin 2]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] (WedgeTwo p →ₗ[ℝ] ℝ) :=
    exteriorPower.alternatingMapLinearEquiv
  apply E.symm.injective
  apply b.ext_alternating
  intro v _
  simp only [E, exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply]
  rw [metric_hodge_eq_wedge p (two_add_two p)]
  exact (basis_wedgePairing p b ho hb (orderedPair i) v).trans <|
    (delta_det_pair i v).trans
      (basis_metricPairing p b hb (orderedPair (ASDGeometry.complementaryPair i)) v).symm

private theorem basis_orderedPair (p : S4) (b : Basis (Fin 4) ℝ (Tangent p)) (i : Fin 6) :
    b ∘ orderedPair i = ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] := by
  funext j
  fin_cases j <;> rfl

run_cmd recordBoundary "NATIVE_FRAME_ACTION_END"

theorem roundHodgeTwo_exact :
  ∀ p : S4StereographicMetric.S4,
    (∀ (hn : 2 + 2 = Module.finrank ℝ (TangentSpace (𝓡 4) p))
      (x y : ⋀[ℝ]^2 (TangentSpace (𝓡 4) p)),
      (S4RoundWedgeMetricVolume.roundTangentBilinForm p).exteriorPower 2 (roundHodgeTwo p x) y =
        exteriorPower.wedgePairing (S4RoundWedgeMetricVolume.outwardTopExteriorVolume p) hn x y) ∧
    ∀ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
      (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
      ∀ i : Fin 6,
        roundHodgeTwo p
          (exteriorPower.ιMulti ℝ 2 ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) =
          exteriorPower.ιMulti ℝ 2
            ![b (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)),
              b (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))] := by
  intro p
  constructor
  · intro hn x y
    exact LinearMap.congr_fun (metric_hodge_eq_wedge p hn x) y
  · intro b ho hb i
    simpa only [basis_orderedPair p b] using basis_hodgePair p b ho hb i

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRoundHodgeTwo
