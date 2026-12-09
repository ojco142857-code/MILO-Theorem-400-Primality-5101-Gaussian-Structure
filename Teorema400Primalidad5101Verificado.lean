import Teorema400Primalidad5101
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
  Paquete de Logro #04 — Teorema #400 (`prime_5101 : Nat.Prime 5101`)
  Verificación extendida en Lean 4.36.0 + Mathlib con cuatro motores estructurales
  y Teorema Maestro unificado:
    - Motor 1: Certificado doble de primalidad (cotas de criba + 20 divisiones +
               certificado independiente de Lucas–Pratt con raíz primitiva g = 6).
    - Motor 2: Descomposición gaussiana 5101 = 50² + 51², raíz √(-1) = 101 en ZMod 5101,
               isomorfismo CRT explícito ZMod 5101[i] ≅ ZMod 5101 × ZMod 5101 y normas
               unitarias de h17_5101 y h661_5101.
    - Motor 3: Reducción bilineal exacta (`reduccion_mod_5101`), identidades de norma
               cruzada, contraejemplos de necesidad de U ≠ 0 y V ≠ 0, y caracterización
               de los cuatro puntos triviales (±1, 0), (0, ±1) en el círculo unitario.
    - Motor 4: Aplicación directa al Bloque 4 del Código #3 sobre las 5 clases alcanzables
               d_k = 255 k + 2 (k : Fin 5) de h661_5101 = (681, 995) en ZMod 5101.
    - Teorema Maestro: `teorema_400_maestro_primalidad_y_reduccion_5101`.

  Cero `sorry`, cero `sorryAx`, sin `native_decide`; exclusivamente axiomas estándar.
-/

namespace MILO.Logro400

local instance : Fact (Nat.Prime 5101) := ⟨prime_5101⟩

/-- Multiplicación gaussiana en `ZMod 5101 × ZMod 5101`. -/
def gm5101 (z w : ZMod 5101 × ZMod 5101) : ZMod 5101 × ZMod 5101 :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Exponenciación binaria en `ZMod 5101 × ZMod 5101`. -/
def gp5101Aux : ℕ → ZMod 5101 × ZMod 5101 → ℕ → ZMod 5101 × ZMod 5101 → ZMod 5101 × ZMod 5101
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gp5101Aux fuel (gm5101 b b) (e / 2) (if e % 2 = 1 then gm5101 acc b else acc)

def gp5101 (z : ZMod 5101 × ZMod 5101) (e : ℕ) : ZMod 5101 × ZMod 5101 :=
  gp5101Aux 16 z e (1, 0)

/-- Fases gaussianas del Bloque 4 del Código #3 módulo 5101. -/
def h17_5101 : ZMod 5101 × ZMod 5101 := (3160, 2735)
def h661_5101 : ZMod 5101 × ZMod 5101 := (681, 995)

/-- Lista exhaustiva de los 20 primos ≤ ⌊√5101⌋ = 71. -/
def primosHasta71 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

/-- Motor 1: Cota de criba, 20 restos no nulos y certificado de Lucas–Pratt en `(ZMod 5101)ˣ`
    con generador `g = 6` y factorización `5101 - 1 = 5100 = 2² · 3 · 5² · 17`. -/
theorem certificado_lucas_pratt_y_criba_5101 :
    (71 ^ 2 < 5101 ∧ 5101 < 72 ^ 2) ∧
    (primosHasta71.length = 20 ∧ ∀ p ∈ primosHasta71, 5101 % p ≠ 0) ∧
    (5101 - 1 = 2 ^ 2 * 3 * 5 ^ 2 * 17) ∧
    ((6 : ZMod 5101) ^ 5100 = 1 ∧
     (6 : ZMod 5101) ^ 2550 ≠ 1 ∧
     (6 : ZMod 5101) ^ 1700 ≠ 1 ∧
     (6 : ZMod 5101) ^ 1020 ≠ 1 ∧
     (6 : ZMod 5101) ^ 300 ≠ 1) := by
  have h10 : (6 : ZMod 5101) ^ 10 = 4023 := by decide
  have h50 : (6 : ZMod 5101) ^ 50 = 1217 := by
    have : (6 : ZMod 5101) ^ 50 = ((6 : ZMod 5101) ^ 10) ^ 5 := by rw [← pow_mul]
    rw [this, h10]; decide
  have h100 : (6 : ZMod 5101) ^ 100 = 1799 := by
    have : (6 : ZMod 5101) ^ 100 = ((6 : ZMod 5101) ^ 50) ^ 2 := by rw [← pow_mul]
    rw [this, h50]; decide
  have h300 : (6 : ZMod 5101) ^ 300 = 3999 := by
    have : (6 : ZMod 5101) ^ 300 = ((6 : ZMod 5101) ^ 100) ^ 3 := by rw [← pow_mul]
    rw [this, h100]; decide
  have h510 : (6 : ZMod 5101) ^ 510 = 1309 := by
    have : (6 : ZMod 5101) ^ 510 = ((6 : ZMod 5101) ^ 100) ^ 5 * (6 : ZMod 5101) ^ 10 := by
      rw [← pow_mul, ← pow_add]
    rw [this, h100, h10]; decide
  have h1020 : (6 : ZMod 5101) ^ 1020 = 4646 := by
    have : (6 : ZMod 5101) ^ 1020 = ((6 : ZMod 5101) ^ 510) ^ 2 := by rw [← pow_mul]
    rw [this, h510]; decide
  have h1700 : (6 : ZMod 5101) ^ 1700 = 3486 := by
    have : (6 : ZMod 5101) ^ 1700 = ((6 : ZMod 5101) ^ 100) ^ 17 := by rw [← pow_mul]
    rw [this, h100]; decide
  have h2550 : (6 : ZMod 5101) ^ 2550 = 5100 := by
    have : (6 : ZMod 5101) ^ 2550 = ((6 : ZMod 5101) ^ 510) ^ 5 := by rw [← pow_mul]
    rw [this, h510]; decide
  have h5100 : (6 : ZMod 5101) ^ 5100 = 1 := by
    have : (6 : ZMod 5101) ^ 5100 = ((6 : ZMod 5101) ^ 2550) ^ 2 := by rw [← pow_mul]
    rw [this, h2550]; decide
  refine ⟨by norm_num, ⟨by decide, by decide⟩, by norm_num, ?_⟩
  refine ⟨h5100, by rw [h2550]; decide, by rw [h1700]; decide, by rw [h1020]; decide, by rw [h300]; decide⟩

/-- Motor 2: Descomposición gaussiana `5101 = 50² + 51²`, raíz `ι₀ = 101` de `-1` en `ZMod 5101`,
    inverso `2⁻¹ = 2551`, isomorfismo CRT explícito `(u, v) ↦ (u + 101v, u - 101v)` que respeta
    la multiplicación gaussiana y la norma, y normas unitarias de `h17_5101` y `h661_5101`. -/
theorem descomposicion_gaussiana_y_anillo_cociente_5101 :
    (50 ^ 2 + 51 ^ 2 = 5101 ∧ 101 ^ 2 + 1 = 2 * 5101) ∧
    ((101 : ZMod 5101) ^ 2 = -1 ∧ (2 : ZMod 5101) * 2551 = 1) ∧
    (∀ z w : ZMod 5101 × ZMod 5101,
      let p := gm5101 z w
      (p.1 + 101 * p.2 = (z.1 + 101 * z.2) * (w.1 + 101 * w.2)) ∧
      (p.1 - 101 * p.2 = (z.1 - 101 * z.2) * (w.1 - 101 * w.2)) ∧
      (z.1 ^ 2 + z.2 ^ 2 = (z.1 + 101 * z.2) * (z.1 - 101 * z.2))) ∧
    (h17_5101.1 ^ 2 + h17_5101.2 ^ 2 = 1 ∧ h661_5101.1 ^ 2 + h661_5101.2 ^ 2 = 1) := by
  have hi : (101 : ZMod 5101) ^ 2 = -1 := by decide
  refine ⟨by norm_num, ⟨hi, by decide⟩, ?_, by decide⟩
  intro z w
  dsimp only [gm5101]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(z.2 * w.2) * hi
  · linear_combination -(z.2 * w.2) * hi
  · linear_combination (z.2 ^ 2) * hi

/-- Motor 3a: Especialización de la reducción bilineal empleada en el Bloque 4 de N3. -/
theorem reduccion_mod_5101
    (u v U V : ZMod 5101) (hU : U ≠ 0) (hV : V ≠ 0) :
    let D := v * U + u * V
    let Dp := v * U - u * V
    (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0) := by
  intro D Dp
  have h2 : (2 : ZMod 5101) ≠ 0 := by decide
  constructor
  · rintro (heq | hsum)
    · left
      have hz : (2 : ZMod 5101) * (u * V) = 0 := by
        have hd : D - Dp = 0 := sub_eq_zero.mpr heq
        linear_combination hd
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2)).resolve_right hV
    · right
      have hz : (2 : ZMod 5101) * (v * U) = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2)).resolve_right hU
  · rintro (hu | hv)
    · left
      simp [D, Dp, hu]
    · right
      simp [D, Dp, hv]

/-- Motor 3b: Identidades de norma cruzada, necesidad formal de `U ≠ 0` y `V ≠ 0` (contraejemplos)
    y caracterización exacta de las 4 soluciones triviales en el círculo unitario `u² + v² = 1`. -/
theorem necesidad_hipotesis_y_unidad_5101 :
    (∀ u v U V : ZMod 5101,
      (v * U + u * V) ^ 2 + (u * U - v * V) ^ 2 = (u ^ 2 + v ^ 2) * (U ^ 2 + V ^ 2) ∧
      (v * U - u * V) ^ 2 + (u * U + v * V) ^ 2 = (u ^ 2 + v ^ 2) * (U ^ 2 + V ^ 2)) ∧
    -- Contraejemplo cuando V = 0: D = D' aunque u ≠ 0 y v ≠ 0
    (let u : ZMod 5101 := 1; let v : ZMod 5101 := 1; let U : ZMod 5101 := 1; let V : ZMod 5101 := 0
     (v * U + u * V = v * U - u * V) ∧ u ≠ 0 ∧ v ≠ 0) ∧
    -- Contraejemplo cuando U = 0: D + D' = 0 aunque u ≠ 0 y v ≠ 0
    (let u : ZMod 5101 := 1; let v : ZMod 5101 := 1; let U : ZMod 5101 := 0; let V : ZMod 5101 := 1
     ((v * U + u * V) + (v * U - u * V) = 0) ∧ u ≠ 0 ∧ v ≠ 0) ∧
    -- En el círculo unitario u² + v² = 1, anular una coordenada fija (±1, 0) o (0, ±1)
    (∀ u v : ZMod 5101, u ^ 2 + v ^ 2 = 1 →
      ((u = 0 ∨ v = 0) ↔ ((u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = -1)))) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro u v U V
    exact ⟨by ring, by ring⟩
  · intro u v hnorm
    constructor
    · rintro (hu | hv)
      · rw [hu] at hnorm
        have hv2 : (v - 1) * (v + 1) = 0 := by linear_combination hnorm
        rcases mul_eq_zero.mp hv2 with h1 | h2
        · right; right; left; exact ⟨hu, sub_eq_zero.mp h1⟩
        · right; right; right; exact ⟨hu, eq_neg_of_add_eq_zero_left h2⟩
      · rw [hv] at hnorm
        have hu2 : (u - 1) * (u + 1) = 0 := by linear_combination hnorm
        rcases mul_eq_zero.mp hu2 with h1 | h2
        · left; exact ⟨sub_eq_zero.mp h1, hv⟩
        · right; left; exact ⟨eq_neg_of_add_eq_zero_left h2, hv⟩
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩)
      · exact Or.inr hv
      · exact Or.inr hv
      · exact Or.inl hu
      · exact Or.inl hu

/-- Motor 4: Aplicación directa al Bloque 4 del Código #3 sobre las 5 clases alcanzables
    `d_k = 255 k + 2` (`k : Fin 5`) de `h661_5101 = (681, 995)`: no anulación, norma unitaria
    y equivalencia bilineal universal para cualquier fase `(u, v) ∈ (ZMod 5101)²`. -/
theorem aplicacion_cinco_clases_bloque4_5101 :
    Nat.gcd 4080 1275 = 255 ∧ 1275 / 255 = 5 ∧
    (∀ k : Fin 5,
      let UV := gp5101 h661_5101 (255 * k.val + 2)
      UV.1 ≠ 0 ∧ UV.2 ≠ 0 ∧ UV.1 ^ 2 + UV.2 ^ 2 = 1) ∧
    (∀ k : Fin 5, ∀ u v : ZMod 5101,
      let UV := gp5101 h661_5101 (255 * k.val + 2)
      let D := v * UV.1 + u * UV.2
      let Dp := v * UV.1 - u * UV.2
      (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)) := by
  have h5 : ∀ k : Fin 5,
      let UV := gp5101 h661_5101 (255 * k.val + 2)
      UV.1 ≠ 0 ∧ UV.2 ≠ 0 ∧ UV.1 ^ 2 + UV.2 ^ 2 = 1 := by decide
  refine ⟨by decide, by decide, h5, ?_⟩
  intro k u v
  dsimp only
  obtain ⟨hU, hV, _⟩ := h5 k
  exact reduccion_mod_5101 u v (gp5101 h661_5101 (255 * k.val + 2)).1
    (gp5101 h661_5101 (255 * k.val + 2)).2 hU hV

/-- Teorema Maestro del Logro #04 (Teorema #400): reúne la primalidad de 5101, su doble
    certificación (criba + Lucas–Pratt), la descomposición gaussiana e isomorfismo CRT,
    la reducción bilineal con contraejemplos de necesidad y la aplicación a las 5 clases del Bloque 4. -/
theorem teorema_400_maestro_primalidad_y_reduccion_5101 :
    Nat.Prime 5101 ∧
    ((6 : ZMod 5101) ^ 5100 = 1 ∧ (6 : ZMod 5101) ^ 2550 ≠ 1 ∧
     (6 : ZMod 5101) ^ 1700 ≠ 1 ∧ (6 : ZMod 5101) ^ 1020 ≠ 1 ∧ (6 : ZMod 5101) ^ 300 ≠ 1) ∧
    (50 ^ 2 + 51 ^ 2 = 5101 ∧ (101 : ZMod 5101) ^ 2 = -1) ∧
    (∀ k : Fin 5, ∀ u v : ZMod 5101,
      let UV := gp5101 h661_5101 (255 * k.val + 2)
      let D := v * UV.1 + u * UV.2
      let Dp := v * UV.1 - u * UV.2
      (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)) := by
  exact ⟨prime_5101,
         certificado_lucas_pratt_y_criba_5101.2.2.2,
         ⟨descomposicion_gaussiana_y_anillo_cociente_5101.1.1,
          descomposicion_gaussiana_y_anillo_cociente_5101.2.1.1⟩,
         aplicacion_cinco_clases_bloque4_5101.2.2.2⟩

#print axioms prime_5101
#print axioms certificado_lucas_pratt_y_criba_5101
#print axioms descomposicion_gaussiana_y_anillo_cociente_5101
#print axioms reduccion_mod_5101
#print axioms necesidad_hipotesis_y_unidad_5101
#print axioms aplicacion_cinco_clases_bloque4_5101
#print axioms teorema_400_maestro_primalidad_y_reduccion_5101

end MILO.Logro400
