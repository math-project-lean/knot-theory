import KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.EquivFin

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private def b655Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B655:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aa1ff2eae295_B655_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B655" then
    IO.FS.withFile "B655_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.NativeNormalHeatKernelEmbedding

run_cmd b655Boundary "BEGIN"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Z := E4 × E4
private abbrev I := Fin 2 × Fin 2
private abbrev C := EuclideanSpace ℂ I
private abbrev Pair := WithLp 2 (C × C)
private abbrev F8 := EuclideanSpace ℂ (Fin 8)
private abbrev M8 := F8 →L[ℂ] F8
private abbrev Chiral := C →L[ℂ] C

private abbrev columnIndex : I ⊕ I ≃ Fin 8 :=
  (Fintype.equivFin (I ⊕ I)).trans
    (Equiv.cast (congrArg Fin (by decide : Fintype.card (I ⊕ I) = 8)))

private abbrev splitCoordinates : Pair ≃ₗᵢ[ℂ] F8 :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : I ⊕ I => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ columnIndex)

private def slice (y : E4) (x : E4) : Z := (x, y)

private theorem isOpen_slice (y : E4) {O : Set Z} (hO : IsOpen O) :
    IsOpen (slice y ⁻¹' O) :=
  hO.preimage (continuous_id.prodMk continuous_const)

private theorem smooth_comp
    {V S T : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    {O : Set Z} {A : Z → S →L[ℂ] T} {B : Z → V →L[ℂ] S}
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (fun z => (A z).comp (B z)) O :=
  ((ContinuousLinearMap.compL ℂ V S T).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hA.prodMk hB)

private def chiralDirac (A : Fin 4 → E4 → Chiral) (B : E4 → Chiral)
    (f : E4 → C) (x : E4) : C :=
  (∑ i : Fin 4, A i x (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)))) + B x (f x)

private def pairDirac (A : Bool → Fin 4 → E4 → Chiral) (B : Bool → E4 → Chiral)
    (f : E4 → Pair) (x : E4) : Pair :=
  WithLp.toLp 2
    (chiralDirac (A true) (B true) (fun y => (WithLp.ofLp (f y)).2) x,
     chiralDirac (A false) (B false) (fun y => (WithLp.ofLp (f y)).1) x)

private theorem chiralDirac_eq_of_eqOn {V : Set E4} (hV : IsOpen V)
    (A : Fin 4 → E4 → Chiral) (B : E4 → Chiral) {f g : E4 → C} (h : EqOn f g V) :
    EqOn (chiralDirac A B f) (chiralDirac A B g) V := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact h hy
  unfold chiralDirac
  rw [he.fderiv_eq, h hx]

private theorem pairDirac_eq_of_eqOn {V : Set E4} (hV : IsOpen V)
    (A : Bool → Fin 4 → E4 → Chiral) (B : Bool → E4 → Chiral)
    {f g : E4 → Pair} (h : EqOn f g V) :
    EqOn (pairDirac A B f) (pairDirac A B g) V := by
  have h1 : EqOn (fun x => (WithLp.ofLp (f x)).1) (fun x => (WithLp.ofLp (g x)).1) V :=
    fun x hx => congrArg (fun t : Pair => (WithLp.ofLp t).1) (h hx)
  have h2 : EqOn (fun x => (WithLp.ofLp (f x)).2) (fun x => (WithLp.ofLp (g x)).2) V :=
    fun x hx => congrArg (fun t : Pair => (WithLp.ofLp t).2) (h hx)
  intro x hx
  exact congrArg (WithLp.toLp 2) (congrArg₂ Prod.mk
    (chiralDirac_eq_of_eqOn hV (A true) (B true) h2 hx)
    (chiralDirac_eq_of_eqOn hV (A false) (B false) h1 hx))

private def projectedDirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Bool → Fin 4 → E4 → Chiral) (B : Bool → E4 → Chiral)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    (f : E4 → F) (x : E4) : F :=
  G x (pairDirac A B (fun t => H t (f t)) x)

private theorem projectedDirac_readout {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Set E4} (hV : IsOpen V)
    (A : Bool → Fin 4 → E4 → Chiral) (B : Bool → E4 → Chiral)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair)
    {f : E4 → F} {g : E4 → Pair} (h : EqOn (fun t => H t (f t)) g V) :
    EqOn (projectedDirac A B G H f) (fun x => G x (pairDirac A B g x)) V :=
  fun x hx => congrArg (G x) (pairDirac_eq_of_eqOn hV A B h hx)

private def pairSymbol (A : Bool → Fin 4 → E4 → Chiral)
    (φ : E4 → ℝ) (x : E4) (v : Pair) : Pair :=
  let q := WithLp.ofLp v
  WithLp.toLp 2
    (∑ i : Fin 4, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • A true i x q.2,
     ∑ i : Fin 4, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • A false i x q.1)

run_cmd b655Boundary "SAME_PHYSICAL_DIRAC_AND_OPEN_GERM_LOCALITY"

private theorem constant_transport_twice
    (A : Bool → Fin 4 → E4 → Chiral) (B : Bool → E4 → Chiral)
    (L : Pair ≃ₗᵢ[ℂ] F8) (f : E4 → F8) (x : E4) :
    let G : E4 → Pair →L[ℂ] F8 := fun _ => L.toContinuousLinearEquiv.toContinuousLinearMap
    let H : E4 → F8 →L[ℂ] Pair := fun _ => L.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let g : E4 → Pair := fun t => L.symm (f t)
    projectedDirac A B G H (projectedDirac A B G H f) x =
      L (pairDirac A B (pairDirac A B g) x) := by
  dsimp only
  change L (pairDirac A B (fun t => L.symm (L (pairDirac A B (fun z => L.symm (f z)) t))) x) =
     L (pairDirac A B (pairDirac A B (fun z => L.symm (f z))) x)
  simp only [LinearIsometryEquiv.symm_apply_apply]

run_cmd b655Boundary "CONSTANT_SPLIT_COORDINATE_TRANSPORT_OF_SQUARE"

private def originalSquareClaim : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let Z := E × E
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2)
  let Pair := WithLp 2 (C × C)
  ∀ (n : ℕ), 0 < n →
  let F := EuclideanSpace ℂ (Fin n)
  let M := F →L[ℂ] F
  let basis := fun j : Fin n => EuclideanSpace.single j (1 : ℂ)
  ∀ (U : Set E), IsOpen U →
    ∀ (A : Bool → Fin 4 → E → C →L[ℂ] C) (B : Bool → E → C →L[ℂ] C),
      (∀ s i, ContDiffOn ℝ ∞ (A s i) U) →
      (∀ s, ContDiffOn ℝ ∞ (B s) U) →
    ∀ (G : E → Pair →L[ℂ] F) (H : E → F →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ H U →
      (∀ x ∈ U, ∀ q : Pair, H x (G x q) = q) →
    let Act := fun (s : Bool) (f : E → C) (x : E) =>
      (∑ i : Fin 4, A s i x (fderiv ℝ f x (e i))) + B s x (f x)
    let D := fun (f : E → Pair) (x : E) =>
      (WithLp.toLp 2
        (Act true (fun y => (WithLp.ofLp (f y)).2) x,
         Act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
    let Dp := fun (f : E → F) (x : E) => G x (D (fun y => H y (f y)) x)
    ∀ (Ω : Set Z), IsOpen Ω →
    ∀ (X : Z → E), ContDiffOn ℝ ∞ X Ω →
      Set.MapsTo X Ω U →
      let S := fun z : Z => (X z, z.2)
      let O := S '' Ω
      IsOpen O →
      ∀ (Inv : Z → Z), ContDiffOn ℝ ∞ Inv O →
        (∀ z ∈ Ω, Inv (S z) = z) →
        (∀ w ∈ O, Inv w ∈ Ω ∧ S (Inv w) = w ∧ (Inv w).2 = w.2) →
      ∃ (DN : (Z → F) → Z → F) (P : (Z → M) → Z → M),
        (∀ (f : Z → F) (z : Z),
          DN f z = Dp (fun x : E => f (Inv (x, z.2))) (X z)) ∧
        (∀ f : Z → F, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (DN f) Ω) ∧
        (∀ (W : Z → M) (z : Z),
          P W z = ∑ j : Fin n,
            (PiLp.proj 2 (fun _ : Fin n => ℂ) j).smulRight
              (DN (DN (fun w : Z => W w (basis j))) z)) ∧
        (∀ (W : Z → M), ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ (P W) Ω) ∧
        (∀ (W : Z → M), ContDiffOn ℝ ∞ W Ω → ∀ z ∈ Ω, ∀ v : F,
          P W z v = Dp (Dp (fun x : E => W (Inv (x, z.2)) v)) (X z) ∧
          G (X z) (H (X z) (P W z v)) = P W z v) ∧
        (∀ f g : Z → M, Set.EqOn f g Ω → Set.EqOn (P f) (P g) Ω) ∧
        ∀ (f g : Z → M), ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
          ∀ (t s : ℝ) z, z ∈ Ω →
            P (fun w : Z => t • f w + s • g w) z = t • P f z + s • P g z

private def embeddingClaim : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let Z := E × E
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let I := Fin 2 × Fin 2
  let C := EuclideanSpace ℂ I
  let Pair := WithLp 2 (C × C)
  let F₈ := EuclideanSpace ℂ (Fin 8)
  let M₈ := F₈ →L[ℂ] F₈
  let idx : I ⊕ I ≃ Fin 8 := (Fintype.equivFin (I ⊕ I)).trans
    (Equiv.cast (congrArg Fin (by decide : Fintype.card (I ⊕ I) = 8)))
  let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : I ⊕ I => ℂ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
  let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
  let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  ∀ (n : ℕ), 0 < n →
  let F := EuclideanSpace ℂ (Fin n)
  let M := F →L[ℂ] F
  ∀ (U : Set E), IsOpen U →
    ∀ (Ac : Bool → Fin 4 → E → C →L[ℂ] C) (Bc : Bool → E → C →L[ℂ] C),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) U) →
      (∀ s, ContDiffOn ℝ ∞ (Bc s) U) →
    ∀ (G : E → Pair →L[ℂ] F) (H : E → F →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ H U →
      (∀ x ∈ U, ∀ q : Pair, H x (G x q) = q) →
    let act := fun (s : Bool) (f : E → C) (x : E) =>
      (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (e i))) + Bc s x (f x)
    let D := fun (f : E → Pair) (x : E) =>
      (WithLp.toLp 2
        (act true (fun y => (WithLp.ofLp (f y)).2) x,
         act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
    let Dp := fun (f : E → F) (x : E) => G x (D (fun y => H y (f y)) x)
    let proj := fun (x : E) => (G x).comp (H x)
    let K₀ := fun (φ : E → ℝ) (x : E) (u : Pair) =>
      let q := WithLp.ofLp u
      (WithLp.toLp 2
        (∑ i : Fin 4, fderiv ℝ φ x (e i) • Ac true i x q.2,
         ∑ i : Fin 4, fderiv ℝ φ x (e i) • Ac false i x q.1) : Pair)
    let Kp := fun (φ : E → ℝ) (x : E) (v : F) => G x (K₀ φ x (H x v))
    ∀ (Ω : Set Z), IsOpen Ω →
    ∀ (X : Z → E), ContDiffOn ℝ ∞ X Ω →
      Set.MapsTo X Ω U → Set.MapsTo Prod.snd Ω U →
      let S := fun z : Z => (X z, z.2)
      let O := S '' Ω
      IsOpen O →
      ∀ (Inv : Z → Z), ContDiffOn ℝ ∞ Inv O →
        (∀ z ∈ Ω, Inv (S z) = z) →
        (∀ w ∈ O, Inv w ∈ Ω ∧ S (Inv w) = w ∧ (Inv w).2 = w.2) →
      let kernel := fun (W : Z → M₈) (w : Z) =>
        (G w.1).comp (Xiᵢ.comp ((W (Inv w)).comp (Xiₗ.comp (H w.2))))
      ∃ P : (Z → M₈) → Z → M₈,
        (∀ (W : Z → M₈), ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ (P W) Ω) ∧
        (∀ f g : Z → M₈, Set.EqOn f g Ω → Set.EqOn (P f) (P g) Ω) ∧
        (∀ (f g : Z → M₈), ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
          ∀ (t s : ℝ) z, z ∈ Ω →
            P (fun w : Z => t • f w + s • g w) z = t • P f z + s • P g z) ∧
        (∀ (W : Z → M₈), ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ (kernel W) O) ∧
        (∀ (W : Z → M₈) w, w ∈ O → ∀ v : F,
          proj w.1 (kernel W w v) = kernel W w v ∧
          kernel W w (proj w.2 v) = kernel W w v) ∧
        ∀ (W : Z → M₈), ContDiffOn ℝ ∞ W Ω →
          ∀ (φ : E → ℝ),
          ∀ w ∈ O, ∀ v : F,
            let f := fun x : E => kernel W (x, w.2) v
            let g := fun x : E => Xi.symm (W (Inv (x, w.2)) (Xi (H w.2 v)))
            Dp (Dp f) w.1 = kernel (P W) w v ∧
            Kp φ w.1 (Dp f w.1) + Dp (fun x => Kp φ x (f x)) w.1 =
              G w.1 (K₀ φ w.1 (D g w.1) + D (fun x => K₀ φ x (g x)) w.1)

private theorem embedding_from_original_square (squareInput : originalSquareClaim) : embeddingClaim := by
  unfold embeddingClaim
  dsimp only
  intro n _hn U hU A B hA hB G H hG hH hHG Ω hΩ X hX hXU hYU hO Inv hI hIL hIR
  let F := EuclideanSpace ℂ (Fin n)
  let Xi : Pair ≃ₗᵢ[ℂ] F8 := splitCoordinates
  let XiL : Pair →L[ℂ] F8 := Xi.toContinuousLinearEquiv.toContinuousLinearMap
  let XiI : F8 →L[ℂ] Pair := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S (z : Z) : Z := (X z, z.2)
  let O : Set Z := S '' Ω
  let G8 : E4 → Pair →L[ℂ] F8 := fun _ => XiL
  let H8 : E4 → F8 →L[ℂ] Pair := fun _ => XiI
  let D : (E4 → Pair) → E4 → Pair := pairDirac A B
  let Dp : (E4 → F) → E4 → F := projectedDirac A B G H
  let K0 : (E4 → ℝ) → E4 → Pair → Pair := pairSymbol A
  let Kp (φ : E4 → ℝ) (x : E4) (q : F) : F := G x (K0 φ x (H x q))
  let kernel (W : Z → M8) (w : Z) : F →L[ℂ] F :=
    (G w.1).comp (XiI.comp ((W (Inv w)).comp (XiL.comp (H w.2))))
  have hHG8 : ∀ x ∈ U, ∀ q : Pair, H8 x (G8 x q) = q := by
    intro x hx q
    exact Xi.symm_apply_apply q
  have applied := squareInput 8 (by decide) U hU A B hA hB G8 H8
    contDiffOn_const contDiffOn_const hHG8 Ω hΩ X hX hXU hO Inv hI hIL hIR
  obtain ⟨_DN, P, _hDN, _hDNs, _hPcol, hPs, hPread, hPcongr, hPlin⟩ := applied
  have hPvalue (W : Z → M8) (hW : ContDiffOn ℝ ∞ W Ω) (z : Z) (hz : z ∈ Ω)
      (q : F8) :
      P W z q = projectedDirac A B G8 H8
        (projectedDirac A B G8 H8 (fun x => W (Inv (x, z.2)) q)) (X z) :=
    (hPread W hW z hz q).1
  have hXU' : MapsTo Prod.fst O U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hXU hz
  have hYU' : MapsTo Prod.snd O U := by
    rintro _ ⟨z, hz, rfl⟩
    change z.2 ∈ U
    exact hYU hz
  have hIO : MapsTo Inv O Ω := fun w hw => (hIR w hw).1
  have hGo : ContDiffOn ℝ ∞ (fun w : Z => G w.1) O :=
    hG.comp contDiff_fst.contDiffOn hXU'
  have hHo : ContDiffOn ℝ ∞ (fun w : Z => H w.2) O :=
    hH.comp contDiff_snd.contDiffOn hYU'
  refine ⟨P, hPs, hPcongr, hPlin, ?_, ?_, ?_⟩
  · intro W hW
    change ContDiffOn ℝ ∞ (kernel W) O
    have hWInv : ContDiffOn ℝ ∞ (fun w : Z => W (Inv w)) O :=
      hW.comp hI hIO
    exact smooth_comp hGo (smooth_comp contDiffOn_const
      (smooth_comp hWInv (smooth_comp contDiffOn_const hHo)))
  · intro W w hw v
    constructor
    · change G w.1
        (H w.1 (G w.1 (Xi.symm (W (Inv w) (Xi (H w.2 v)))))) =
        G w.1 (Xi.symm (W (Inv w) (Xi (H w.2 v))))
      rw [hHG w.1 (hXU' hw)]
    · change G w.1
        (Xi.symm (W (Inv w) (Xi (H w.2 (G w.2 (H w.2 v)))))) =
        G w.1 (Xi.symm (W (Inv w) (Xi (H w.2 v))))
      rw [hHG w.2 (hYU' hw)]
  intro W hW φ w hw v
  let q : F8 := Xi (H w.2 v)
  let V : Set E4 := slice w.2 ⁻¹' O
  let f8 (x : E4) : F8 := W (Inv (x, w.2)) q
  let g (x : E4) : Pair := Xi.symm (f8 x)
  let f (x : E4) : F := kernel W (x, w.2) v
  have hV : IsOpen V := isOpen_slice w.2 hO
  have hx0 : w.1 ∈ V := show (w.1, w.2) ∈ O from hw
  have hVU : ∀ x ∈ V, x ∈ U := fun x hx => hXU' (show (x, w.2) ∈ O from hx)
  have hfg : EqOn (fun x => H x (f x)) g V := by
    intro x hx
    change H x (G x (g x)) = g x
    exact hHG x (hVU x hx) (g x)
  have hdPhys : EqOn (Dp f) (fun x => G x (D g x)) V :=
    projectedDirac_readout hV A B G H hfg
  have hdRead : EqOn (fun x => H x (Dp f x)) (D g) V := by
    intro x hx
    exact (congrArg (H x) (hdPhys hx)).trans (hHG x (hVU x hx) (D g x))
  have hPhysSquare : Dp (Dp f) w.1 = G w.1 (D (D g) w.1) :=
    projectedDirac_readout hV A B G H hdRead hx0
  have hKRead : EqOn (fun x => H x (Kp φ x (f x))) (fun x => K0 φ x (g x)) V := by
    intro x hx
    change H x (G x (K0 φ x (H x (f x)))) = K0 φ x (g x)
    have hRead : H x (f x) = g x := hfg hx
    rw [hHG x (hVU x hx), hRead]
  have hCross : Dp (fun x => Kp φ x (f x)) w.1 =
      G w.1 (D (fun x => K0 φ x (g x)) w.1) :=
    projectedDirac_readout hV A B G H hKRead hx0
  have hz := hIR w hw
  have hCenter : (Inv w).2 = w.2 := hz.2.2
  have hLeft : X (Inv w) = w.1 := congrArg Prod.fst hz.2.1
  have h8 : P W (Inv w) q = projectedDirac A B G8 H8
      (projectedDirac A B G8 H8 f8) w.1 := by
    have hp := hPvalue W hW (Inv w) hz.1 q
    rw [hCenter, hLeft] at hp
    exact hp
  have hEmbed : kernel (P W) w v = G w.1 (D (D g) w.1) := by
    change G w.1 (Xi.symm (P W (Inv w) q)) = G w.1 (D (D g) w.1)
    rw [h8, constant_transport_twice A B Xi f8 w.1, Xi.symm_apply_apply]
  change Dp (Dp f) w.1 = kernel (P W) w v ∧
    Kp φ w.1 (Dp f w.1) + Dp (fun x => Kp φ x (f x)) w.1 =
      G w.1 (K0 φ w.1 (D g w.1) + D (fun x => K0 φ x (g x)) w.1)
  refine ⟨hPhysSquare.trans hEmbed.symm, ?_⟩
  change G w.1 (K0 φ w.1 (H w.1 (Dp f w.1))) + Dp (fun x => Kp φ x (f x)) w.1 =
    G w.1 (K0 φ w.1 (D g w.1) + D (fun x => K0 φ x (g x)) w.1)
  have hRead : H w.1 (Dp f w.1) = D g w.1 := hdRead hx0
  rw [hRead, hCross, map_add]

run_cmd b655Boundary "EMBEDDING_FROM_ACTUAL_PHYSICAL_SQUARE_FORMULA"

theorem the_same_projected_physical_operator_transports_the_normal_coefficients : embeddingClaim :=
  embedding_from_original_square
    KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients.physical_projected_dirac_square_pulls_back_to_smooth_normal_kernel_coefficients

run_cmd b655Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeNormalHeatKernelEmbedding
