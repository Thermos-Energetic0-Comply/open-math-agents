import Mathlib

-- Finite data behind the sieve certificates (generated).

example : (11 + 1) % 3 = 0 := by decide +kernel
example : (1134106287793 + 1) % 567053143897 = 0 := by decide +kernel
example : (117765004537 + 1) % 65927 = 0 := by decide +kernel
example : (117765004537 + 1) % 893147 = 0 := by decide +kernel
example : (1259 + 1) % 3 = 0 := by decide +kernel
example : (1259804876441 + 1) % 100279 = 0 := by decide +kernel
example : (1259804876441 + 1) % 9649 = 0 := by decide +kernel
example : (13309353353 + 1) % 11 = 0 := by decide +kernel
example : (13309353353 + 1) % 3 = 0 := by decide +kernel
example : (136992911173 + 1) % 9785207941 = 0 := by decide +kernel
example : (14341 + 1) % 71 = 0 := by decide +kernel
example : (1493900564581 + 1) % 14341 = 0 := by decide +kernel
example : (157 + 1) % 79 = 0 := by decide +kernel
example : (1591150987961 + 1) % 3 = 0 := by decide +kernel
example : (17 + 1) % 3 = 0 := by decide +kernel
example : (1759 + 1) % 11 = 0 := by decide +kernel
example : (178597198237 + 1) % 467 = 0 := by decide +kernel
example : (1838247862229 + 1) % 3 = 0 := by decide +kernel
example : (23233706849 + 1) % 3 = 0 := by decide +kernel
example : (23233706849 + 1) % 31247 = 0 := by decide +kernel
example : (250739578049 + 1) % 128584399 = 0 := by decide +kernel
example : (25669713977 + 1) % 3 = 0 := by decide +kernel
example : (2617 + 1) % 7 = 0 := by decide +kernel
example : (2781469 + 1) % 278147 = 0 := by decide +kernel
example : (278147 + 1) % 3 = 0 := by decide +kernel
example : (2879 + 1) % 3 = 0 := by decide +kernel
example : (3034173155873 + 1) % 3 = 0 := by decide +kernel
example : (3034173155873 + 1) % 41 = 0 := by decide +kernel
example : (31247 + 1) % 3 = 0 := by decide +kernel
example : (313 + 1) % 157 = 0 := by decide +kernel
example : (32581404001 + 1) % 2617 = 0 := by decide +kernel
example : (32581404001 + 1) % 7 = 0 := by decide +kernel
example : (328813 + 1) % 17 = 0 := by decide +kernel
example : (334305543667 + 1) % 41 = 0 := by decide +kernel
example : (379808347181 + 1) % 11 = 0 := by decide +kernel
example : (379808347181 + 1) % 3 = 0 := by decide +kernel
example : (39184289777 + 1) % 2879 = 0 := by decide +kernel
example : (39184289777 + 1) % 3 = 0 := by decide +kernel
example : (409199473997 + 1) % 3 = 0 := by decide +kernel
example : (41 + 1) % 3 = 0 := by decide +kernel
example : (41 + 1) % 7 = 0 := by decide +kernel
example : (454651783349 + 1) % 17 = 0 := by decide +kernel
example : (454651783349 + 1) % 3 = 0 := by decide +kernel
example : (467 + 1) % 3 = 0 := by decide +kernel
example : (4680277611337 + 1) % 334305543667 = 0 := by decide +kernel
example : (4680277611337 + 1) % 7 = 0 := by decide +kernel
example : (567053143897 + 1) % 328813 = 0 := by decide +kernel
example : (567053143897 + 1) % 862273 = 0 := by decide +kernel
example : (65927 + 1) % 3 = 0 := by decide +kernel
example : (71 + 1) % 3 = 0 := by decide +kernel
example : (862273 + 1) % 17 = 0 := by decide +kernel
example : (893147 + 1) % 3 = 0 := by decide +kernel
example : (94046224813 + 1) % 1259 = 0 := by decide +kernel
example : (9785207941 + 1) % 1759 = 0 := by decide +kernel
example : (9785207941 + 1) % 2781469 = 0 := by decide +kernel
example : (2 ^ (2 * 1613) + 1) % 13309353353 = 0 := by decide +kernel
example : (2 ^ (2 * 1637) + 1) % 1493900564581 = 0 := by decide +kernel
example : (2 ^ (2 * 1723) + 1) % 136992911173 = 0 := by decide +kernel
example : (2 ^ (2 * 1759) + 1) % 1259804876441 = 0 := by decide +kernel
example : (2 ^ (2 * 1801) + 1) % 23233706849 = 0 := by decide +kernel
example : (2 ^ (2 * 1913) + 1) % 1591150987961 = 0 := by decide +kernel
example : (2 ^ (2 * 2003) + 1) % 250739578049 = 0 := by decide +kernel
example : (2 ^ (2 * 2179) + 1) % 409199473997 = 0 := by decide +kernel
example : (2 ^ (2 * 2203) + 1) % 379808347181 = 0 := by decide +kernel
example : (2 ^ (2 * 2521) + 1) % 32581404001 = 0 := by decide +kernel
example : (2 ^ (2 * 2699) + 1) % 25669713977 = 0 := by decide +kernel
example : (2 ^ (2 * 2789) + 1) % 39184289777 = 0 := by decide +kernel
example : (2 ^ (2 * 3011) + 1) % 1838247862229 = 0 := by decide +kernel
example : (2 ^ (2 * 3019) + 1) % 3034173155873 = 0 := by decide +kernel
example : (2 ^ (2 * 3083) + 1) % 4680277611337 = 0 := by decide +kernel
example : (2 ^ (2 * 3323) + 1) % 454651783349 = 0 := by decide +kernel
example : (2 ^ (2 * 3433) + 1) % 94046224813 = 0 := by decide +kernel
example : (2 ^ (2 * 3671) + 1) % 117765004537 = 0 := by decide +kernel
example : (2 ^ (2 * 3677) + 1) % 1134106287793 = 0 := by decide +kernel
example : (2 ^ (2 * 3863) + 1) % 178597198237 = 0 := by decide +kernel
example : (100279 + 1) % (5 ^ 1) = 0 := by decide +kernel
example : (128584399 + 1) % (5 ^ 2) = 0 := by decide +kernel
example : (250739578049 + 1) % (5 ^ 2) = 0 := by decide +kernel
example : (79 + 1) % (5 ^ 1) = 0 := by decide +kernel
example : (9649 + 1) % (5 ^ 2) = 0 := by decide +kernel
example : (1259 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (1591150987961 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (1838247862229 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (25669713977 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (409199473997 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (467 + 1) % (3 ^ 2) = 0 := by decide +kernel
example : (71 + 1) % (3 ^ 2) = 0 := by decide +kernel
