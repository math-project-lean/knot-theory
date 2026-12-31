import KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularResidueGluesInTheSameCoarseAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B901:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0fc9134f9fe1_B901_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B901" then
    IO.FS.withFile "B901_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter
open scoped BigOperators

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
private def angularGenerator : Mat :=
  Matrix.diagonal (![Complex.I, -Complex.I] : Fin 2 → ℂ)

private theorem unitaryLeft {M : Mat} (h : M ∈ SU) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem unitaryRight {M : Mat} (h : M ∈ SU) : M * M.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem angularGeneratorSkew : angularGenerator.conjTranspose = -angularGenerator := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [angularGenerator, Matrix.conjTranspose_apply]

private theorem angularGeneratorTrace : Matrix.trace angularGenerator = 0 := by
  simp [angularGenerator]

private theorem diagonalCommutesWithGenerator (M : Mat) (h01 : M 0 1 = 0)
    (h10 : M 1 0 = 0) : M * angularGenerator = angularGenerator * M := by
  have hDiag : M = Matrix.diagonal (fun a => M a a) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h01, h10]
  conv_lhs => rw [hDiag]
  conv_rhs => rw [hDiag]
  simp [angularGenerator, Matrix.diagonal_mul_diagonal, mul_comm]

private theorem conjugatedRealGeneratorLie {M : Mat} (h : M ∈ SU) (r : ℝ) :
    (r • (M * angularGenerator * M.conjTranspose)).conjTranspose =
      -(r • (M * angularGenerator * M.conjTranspose)) ∧
    Matrix.trace (r • (M * angularGenerator * M.conjTranspose)) = 0 := by
  constructor
  · simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, angularGeneratorSkew, neg_mul, mul_neg,
      smul_neg, mul_assoc]
  · rw [Matrix.trace_smul, Matrix.trace_mul_comm (M * angularGenerator) M.conjTranspose,
      ← mul_assoc, unitaryLeft h, one_mul, angularGeneratorTrace, smul_zero]

run_cmd recordBoundary "ORIGINAL_ANGULAR_GENERATOR_AND_UNITARY_CONJUGATION"

private theorem smoothBaseProduct {x : Sphere} {f g : Sphere → ℂ}
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f x)
    (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ g x) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun y => f y * g y) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp x
    (hf.prodMk_space hg)

private theorem smoothMatrixProduct {x : Sphere} {A B : Sphere → Mat}
    (hA : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => A p a b) x)
    (hB : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => B p a b) x)
    (a b : Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => (A p * B p) a b) x := by
  have hExpand : (fun p => (A p * B p) a b) =
      (fun p => A p a 0 * B p 0 b) + (fun p => A p a 1 * B p 1 b) := by
    funext p
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply]
  rw [hExpand]
  exact (smoothBaseProduct (hA a 0) (hB 0 b)).add (smoothBaseProduct (hA a 1) (hB 1 b))

private theorem smoothTangentProduct {x : TangentBundle (𝓡 4) Sphere}
    {f g : TangentBundle (𝓡 4) Sphere → ℂ}
    (hf : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ f x)
    (hg : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ g x) :
    ContMDiffAt (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞ (fun y => f y * g y) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp x
    (hf.prodMk_space hg)

run_cmd recordBoundary "SMOOTH_MATRIX_AND_TANGENT_EVALUATION"

theorem the_original_angular_residue_glues_in_the_same_coarse_atlas :
let S := S4StereographicMetric.S4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K),
  (∀ i, IsOpen (U i)) → (∀ p : S, ∃ i, p ∈ U i) →
  (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ G) →
  (∀ i p, p ∈ U i → g i i p = 1) →
  (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) →
  let Vec := fun p : S => TangentSpace (𝓡 4) p;
  let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
  ∀ (J : Set ι) (O : Set S) (η : (p : S) → Vec p →L[ℝ] ℝ),
    IsOpen O →
    closure {p : S | η p ≠ 0} ⊆ ⋃ i ∈ J, U i →
    (∀ i ∈ J, ∀ j ∈ J, ∀ p ∈ U i ∩ U j, g i j p 0 1 = 0 ∧ g i j p 1 0 = 0) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun t : TangentBundle (𝓡 4) S => η t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' O) →
    ∃ D : ι → (p : S) → Vec p →L[ℝ] K,
      (∀ i a b, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
        (fun t : TangentBundle (𝓡 4) S => D i t.proj t.snd a b)
        ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' (O ∩ U i))) ∧
      (∀ i p, η p = 0 → D i p = 0) ∧
      (∀ i ∈ J, ∀ p ∈ U i, ∀ v : Vec p, D i p v = (η p v) • H) ∧
      (∀ i j p, p ∈ U i ∩ U j → ∀ v : Vec p,
        D j p v = g i j p * D i p v * g j i p) ∧
      ∀ i p, p ∈ U i → ∀ v : Vec p,
        (D i p v).conjTranspose = -(D i p v) ∧ Matrix.trace (D i p v) = 0 := by
  intro S K G ι U g hOpen _hCover hSmooth hSU hId hCocycle Vec H J O η hO hSupport hDiag hη
  classical
  let C : Set S := closure {p : S | η p ≠ 0}
  have hClosed : IsClosed C := isClosed_closure
  have hPrefer (p : S) (hp : p ∈ C) : ∃ k ∈ J, p ∈ U k := by
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.mp (hSupport hp)
    exact ⟨k, hk, hpk⟩
  choose chart hChartJ hChartMem using hPrefer
  let D (i : ι) (p : S) : Vec p →L[ℝ] K :=
    if hp : p ∈ C then
      (η p).smulRight (g (chart p hp) i p * H * g i (chart p hp) p)
    else 0
  have hZero (i : ι) (p : S) (h : η p = 0) : D i p = 0 := by
    by_cases hp : p ∈ C
    · ext v
      simp [D, hp, h]
    · simp [D, hp]
  have hEtaOutside (p : S) (hp : p ∉ C) : η p = 0 := by
    by_contra hn
    exact hp (subset_closure hn)
  have hPrefConj (k l : ι) (hk : k ∈ J) (hl : l ∈ J)
      (p : S) (hpk : p ∈ U k) (hpl : p ∈ U l) :
      g k l p * H * g l k p = H := by
    have hOff := hDiag k hk l hl p ⟨hpk, hpl⟩
    have hComm : g k l p * H = H * g k l p :=
      diagonalCommutesWithGenerator (g k l p) hOff.1 hOff.2
    have hInv := (hCocycle l k l p hpl hpk hpl).trans (hId l p hpl)
    rw [hComm, mul_assoc, hInv, mul_one]
  have hEval (i k : ι) (hk : k ∈ J) (p : S)
      (hpk : p ∈ U k) (hpi : p ∈ U i) (v : Vec p) :
      D i p v = (η p v) • (g k i p * H * g i k p) := by
    by_cases hp : p ∈ C
    · let l := chart p hp
      have hl : l ∈ J := hChartJ p hp
      have hpl : p ∈ U l := hChartMem p hp
      have hSame : g k i p * H * g i k p = g l i p * H * g i l p := by
        rw [← hCocycle k l i p hpk hpl hpi, ← hCocycle i l k p hpi hpl hpk]
        calc
          _ = g l i p * (g k l p * H * g l k p) * g i l p := by noncomm_ring
          _ = _ := by rw [hPrefConj k l hk hl p hpk hpl]
      simp only [D, dite_eq_left hp, ContinuousLinearMap.smulRight_apply]
      exact congrArg (fun M : K => (η p v) • M) hSame.symm
    · simp [hZero i p (hEtaOutside p hp), hEtaOutside p hp]
  have hAdj (k i : ι) (p : S) (hpk : p ∈ U k) (hpi : p ∈ U i) :
      g i k p = (g k i p).conjTranspose := by
    calc
      g i k p = g i k p * (g k i p * (g k i p).conjTranspose) := by
        rw [unitaryRight (hSU k i p ⟨hpk, hpi⟩), mul_one]
      _ = (g i k p * g k i p) * (g k i p).conjTranspose := (mul_assoc _ _ _).symm
      _ = _ := by rw [hCocycle k i k p hpk hpi hpk, hId k p hpk, one_mul]
  let proj : TangentBundle (𝓡 4) S → S := fun t => t.proj
  have hProj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ proj :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  refine ⟨D, ?_, hZero, ?_, ?_, ?_⟩
  · intro i a b t ht
    apply ContMDiffAt.contMDiffWithinAt
    change ContMDiffAt (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun z : TangentBundle (𝓡 4) S => D i (proj z) z.snd a b) t
    have htO : proj t ∈ O := ht.1
    have htI : proj t ∈ U i := ht.2
    by_cases htC : proj t ∈ C
    · let k := chart (proj t) htC
      have hk : k ∈ J := hChartJ (proj t) htC
      have htK : proj t ∈ U k := hChartMem (proj t) htC
      have hEtaAt : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
          (fun z : TangentBundle (𝓡 4) S => η (proj z) z.snd) t :=
        (hη t htO).contMDiffAt ((hO.preimage hProj.continuous).mem_nhds htO)
      have hEtaComplex : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
          (fun z : TangentBundle (𝓡 4) S => (η (proj z) z.snd : ℂ)) t :=
        Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp t hEtaAt
      have hForward (a' b' : Fin 2) :
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g k i p a' b') (proj t) :=
        (hSmooth k i a' b').contMDiffAt (((hOpen k).inter (hOpen i)).mem_nhds ⟨htK, htI⟩)
      have hReverse (a' b' : Fin 2) :
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i k p a' b') (proj t) :=
        (hSmooth i k a' b').contMDiffAt (((hOpen i).inter (hOpen k)).mem_nhds ⟨htI, htK⟩)
      have hCoeff : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞
          (fun p => (g k i p * H * g i k p) a b) (proj t) :=
        smoothMatrixProduct (smoothMatrixProduct hForward
          (fun a' b' => contMDiffAt_const (c := H a' b'))) hReverse a b
      apply (smoothTangentProduct hEtaComplex (hCoeff.comp t hProj.contMDiffAt)).congr_of_eventuallyEq
      filter_upwards [(((hOpen k).inter (hOpen i)).preimage hProj.continuous).mem_nhds
        (show t ∈ proj ⁻¹' (U k ∩ U i) from ⟨htK, htI⟩)] with z hz
      rw [hEval i k hk (proj z) hz.1 hz.2 z.snd, Matrix.smul_apply]
      rfl
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(hClosed.isOpen_compl.preimage hProj.continuous).mem_nhds
        (show t ∈ proj ⁻¹' Cᶜ from htC)] with z hz
      rw [hZero i (proj z) (hEtaOutside (proj z) hz)]
      rfl
  · intro i hi p hp v
    rw [hEval i i hi p hp hp v, hId i p hp, one_mul, mul_one]
  · intro i j p hp v
    by_cases hpC : p ∈ C
    · let k := chart p hpC
      have hk := hChartJ p hpC
      have hpk := hChartMem p hpC
      rw [hEval j k hk p hpk hp.2 v, hEval i k hk p hpk hp.1 v, mul_smul_comm, smul_mul_assoc]
      congr 1
      calc
        g k j p * H * g j k p =
            (g i j p * g k i p) * H * (g i k p * g j i p) := by
          rw [hCocycle k i j p hpk hp.1 hp.2, hCocycle j i k p hp.2 hp.1 hpk]
        _ = _ := by noncomm_ring
    · simp [hZero i p (hEtaOutside p hpC), hZero j p (hEtaOutside p hpC)]
  · intro i p hp v
    by_cases hpC : p ∈ C
    · let k := chart p hpC
      have hk := hChartJ p hpC
      have hpk := hChartMem p hpC
      rw [hEval i k hk p hpk hp v, hAdj k i p hpk hp]
      exact conjugatedRealGeneratorLie (hSU k i p ⟨hpk, hp⟩) (η p v)
    · simp [hZero i p (hEtaOutside p hpC)]

run_cmd recordBoundary "EXACT_SAME_ATLAS_FORM_AND_ALL_LAWS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularResidueGluesInTheSameCoarseAtlas
